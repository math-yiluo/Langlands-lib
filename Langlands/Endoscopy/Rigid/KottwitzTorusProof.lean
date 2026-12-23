import Langlands.Endoscopy.Rigid.IsocrystalTorusStatement
import Langlands.Endoscopy.Rigid.KottwitzTransport
import Langlands.Endoscopy.Rigid.BasicTorusCongr

/-! # The Kottwitz isomorphism for tori -/

noncomputable section

namespace Langlands.Endoscopy.Rigid

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GroupScheme.TorusPointsTensorGalois
open GaloisCohomology ClassFieldTheory.Local LocalDuality BrauerComparison
open scoped _root_.CategoryTheory.MonObj

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

namespace KottwitzTorus

variable {F K : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] [Field K] [Algebra F K] [IsSepClosure F K]
    {E : DExtension F K} (hE : E.IsDistinguished (Local.invariant F K))
    {S T : CommGroupScheme (Spec (CommRingCat.of F))} (hS : IsTorus S.toGrp)
    {N M : OpenNormalSubgroup Gal(K/F)} (hs : SplitsAt S N)

local notation "Z" => {z // IsBasicCocycle E (𝟙 S.toGrp) z}

private def coordinate (hE : E.IsDistinguished (Local.invariant F K))
    (N : OpenNormalSubgroup Gal(K/F)) : FundamentalCoordinate E N (galoisFixedStage F K N) := by
  apply Classical.choice
  apply FundamentalCoordinate.exists_of_distinguished E N _ E.isEmbedding_incl hE
  rw [Subgroup.index_eq_card, ← IsGalois.card_aut_eq_finrank]
  exact Nat.card_congr (KottwitzFields.equiv N).toEquiv

private def atLevel (hE : E.IsDistinguished (Local.invariant F K)) (hS : IsTorus S.toGrp)
    (hs : SplitsAt S N) (y : Ylat F K S) : Z :=
  KottwitzTransport.representative (coordinate hE N) hS hs y

omit [CharZero F] in
private theorem on_kernel (y : Ylat F K S) (x : DPoints F K) :
    (atLevel hE hS hs y).val.val (E.incl x) = cocharacterEvalHom (cocharacterNorm N y) (x.val N) :=
  KottwitzTransport.restrict (coordinate hE N) hS hs y x

omit [CharZero F] in
private theorem natural (hT : IsTorus T.toGrp) (ht : SplitsAt T N) (f : S ⟶ T) (y : Ylat F K S) :
    atLevel hE hT ht (latticeMap f y) = mapBasicTorus E f (atLevel hE hS hs y) := by
  apply Subtype.ext
  apply Subtype.ext
  funext w
  exact KottwitzTransport.natural (coordinate hE N) hS hs hT ht f y w

private theorem lift (z : Z) (m : Ylat F K S)
    (hm : ∀ x : DPoints F K, z.val.val (E.incl x) = cocharacterEvalHom m (x.val N)) :
    ∃ y : Ylat F K S, BasicH1.mk E _ (atLevel hE hS hs y) = BasicH1.mk E _ z := by
  have hd := hE
  obtain ⟨s,_,hs₁,hs₂,_⟩ := hd
  exact KottwitzTransport.surj (coordinate hE N) hS hs s hs₁ hs₂ z m hm

/-- On a regular torus, the Newton restriction determines the class. -/
private theorem regular (b : Module.Basis (Level.ofSubgroup N).Quot ℤ (Ylat F K S))
    (hb : ∀ (σ : Gal(K/F)) (a : (Level.ofSubgroup N).Quot), torusAction F K S σ (b a) = b (σ • a))
    (y : Ylat F K S) (z : Z)
    (hz : ∀ x : DPoints F K, z.val.val (E.incl x) = cocharacterEvalHom (cocharacterNorm N y) (x.val N)) :
    BasicH1.mk E _ (atLevel hE hS hs y) = BasicH1.mk E _ z := by
  obtain ⟨v,hv⟩ := lift hE hS hs z _ hz
  apply Eq.trans _ hv
  apply (KottwitzTransport.eq_iff (coordinate hE N) hS hs y v).mpr
  apply mem_augmentationImage_of_regular N b hb
  have hn : cocharacterNorm N y = cocharacterNorm N v := by
    apply dPoints_eval_ext hS N
    intro x
    rw [← hz, ← on_kernel hE hS hs v]
    exact basic_restrict_eq hv.symm x
  have he : cocharacterNorm N (y - v) = cocharacterNorm N y - cocharacterNorm N v := by
    simp only [cocharacterNorm, map_sub, Finset.sum_sub_distrib]
  rw [he, hn, sub_self]

private theorem refine_eq (h : M.toSubgroup ≤ N.toSubgroup) (y : Ylat F K S) :
    BasicH1.mk E _ (atLevel hE hS hs y) = BasicH1.mk E _ (atLevel hE hS (hs.mono h) y) := by
  obtain ⟨T,p,b,hT,ht,hb,rfl⟩ := regularTorusLift hS N hs y
  rw [natural hE hT ht hS hs p, natural hE hT (ht.mono h) hS (hs.mono h) p]
  apply mapBasicTorus_eq_of_eq E p
  apply regular hE hT ht b hb
  intro x
  rw [on_kernel, ht.eval_refine h]

private theorem compare (hm : SplitsAt S M) (y : Ylat F K S) :
    BasicH1.mk E _ (atLevel hE hS hs y) = BasicH1.mk E _ (atLevel hE hS hm y) := by
  have hn : (N ⊓ M).toSubgroup ≤ N.toSubgroup := fun _ h => h.1
  have hm' : (N ⊓ M).toSubgroup ≤ M.toSubgroup := fun _ h => h.2
  exact (refine_eq hE hS hs hn y).trans (refine_eq hE hS hm hm' y).symm

private def family (hE : E.IsDistinguished (Local.invariant F K)) : KottwitzTorusFamily E :=
  fun _ hS y => BasicH1.mk E _ (atLevel hE hS
    (Classical.choose_spec (KottwitzFields.exists_level (K := K) hS)) y)

include hs in
private theorem value (y : Ylat F K S) :
    family hE S hS y = BasicH1.mk E _ (atLevel hE hS hs y) :=
  compare hE hS (Classical.choose_spec (KottwitzFields.exists_level (K := K) hS)) hs y

private theorem properties : IsKottwitzTorusFamily E (family hE) := by
  constructor
  · intro S T hS hT f y z z' hz hz'
    obtain ⟨N,hs⟩ := KottwitzFields.exists_level (K := K) hS
    obtain ⟨M,ht⟩ := KottwitzFields.exists_level (K := K) hT
    have hs' := hs.mono (M := N ⊓ M) (fun _ h => h.1)
    have ht' := ht.mono (M := N ⊓ M) (fun _ h => h.2)
    have he : z' = mapBasicTorus E f z := Subtype.ext (Subtype.ext (funext hz'))
    rw [he, value hE hT ht', natural hE hS hs' hT ht' f]
    exact mapBasicTorus_eq_of_eq E f (hz.trans (value hE hS hs' y))
  · intro S hS y N hs z hz x
    exact (basic_restrict_eq (hz.trans (value hE hS hs y)) x).trans (on_kernel hE hS hs y x)

private theorem onto : Function.Surjective (family hE S hS) := by
  intro c
  obtain ⟨z,rfl⟩ := Quotient.exists_rep c
  obtain ⟨N,m,hm⟩ := z.property.2
  obtain ⟨M,hs⟩ := KottwitzFields.exists_level (K := K) hS
  have hn : (N ⊓ M).toSubgroup ≤ N.toSubgroup := fun _ h => h.1
  have hs' := hs.mono (M := N ⊓ M) (fun _ h => h.2)
  have h := lift hE hS hs' z ((N ⊓ M).toSubgroup.relIndex N.toSubgroup • m)
  obtain ⟨y,hy⟩ := h (by
    intro x
    rw [hm, basicTorus_id, cocharacterEvalHom_nsmul, x.property N (N ⊓ M) hn])
  exact ⟨y,(value hE hS hs' y).trans hy⟩

private theorem criterion (y y' : Ylat F K S) :
    family hE S hS y = family hE S hS y' ↔ y - y' ∈ augmentationImage (K := K) (𝟙 S) := by
  obtain ⟨N,hs⟩ := KottwitzFields.exists_level (K := K) hS
  rw [value hE hS hs y, value hE hS hs y']
  exact KottwitzTransport.eq_iff (coordinate hE N) hS hs y y'

private theorem unique (κ : KottwitzTorusFamily E) (hκ : IsKottwitzTorusFamily E κ) :
    family hE = κ := by
  funext S hS y
  obtain ⟨N,hs⟩ := KottwitzFields.exists_level (K := K) hS
  obtain ⟨T,p,b,hT,ht,hb,rfl⟩ := regularTorusLift hS N hs y
  obtain ⟨z,hz⟩ := Quotient.exists_rep (κ T hT (b 1))
  have he := regular hE hT ht b hb (b 1) z (hκ.newton T hT (b 1) N ht z hz)
  rw [value hE hS hs]
  exact hκ.natural T S hT hS p (b 1) (atLevel hE hT ht (b 1)) _ (he.trans hz)
    (KottwitzTransport.natural (coordinate hE N) hT ht hS hs p (b 1))

end KottwitzTorus

open KottwitzTorus in
theorem kottwitzTorus : KottwitzTorusStatement.{u} := by
  intro F K _ _ _ _ _ _ _ _ E hE
  refine ⟨⟨family hE, properties hE, fun S hS => ⟨onto hE hS, criterion hE hS⟩⟩, ?_⟩
  intro κ κ' hκ hκ'
  exact (unique hE κ hκ).symm.trans (unique hE κ' hκ')

end Langlands.Endoscopy.Rigid
