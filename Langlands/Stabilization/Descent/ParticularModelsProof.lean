import Langlands.Stabilization.Descent.ParticularModels
import Langlands.Stabilization.Elliptic.DualModel.Compare
import Langlands.Endoscopy.Rigid.RefinedCocycleProof
import Langlands.Endoscopy.Global.AuxiliaryDualModelsProof

/-! # Dual models with prescribed block coordinates and pinned torus -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 3200
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Descent.ParticularDual

open Langlands.Global GroupScheme GroupScheme.AlgebraicFundamentalGroup
open Langlands.Stabilization.Geometric Elliptic Singular Endoscopy Endoscopy.Data Endoscopy.Generic
open Endoscopy.Nonstandard Endoscopy.LocalDuality Endoscopy.Parameter Ngo
open Elliptic.DualModelConstruction Endoscopy.Global.DualExtension

attribute [local instance] affine finiteType

variable {F : Type} [Field F]
local notation "K" => AlgebraicClosure F
local notation "Γ" => Field.absoluteGaloisGroup F

/-- A commuting block shift preserves each coset defining the matrix L-group. -/
private theorem shift_conj (D : BasedDatum.{0,0,0}) {Q W : Type} [Group Q] [Fintype Q]
    [DecidableEq Q] [Group W] (φ : Q →* basedAutomorphisms D.datum D.base)
    (s : W →* Q) (p : Q) (hc : ∀ w, Commute p (s w)) :
    ∀ x ∈ lgroupCarrier D φ s, (blockShift D p, (1 : W)) * x * (blockShift D p, (1 : W))⁻¹ ∈
      lgroupCarrier D φ s := by
  rintro ⟨g, w⟩ hx
  obtain ⟨y, hy⟩ := (mem_lgroupCarrier D φ s g w).mp hx
  change (blockShift D p * g * (blockShift D p)⁻¹, 1 * w * 1⁻¹) ∈ lgroupCarrier D φ s
  rw [one_mul, inv_one, mul_one, mem_lgroupCarrier]
  refine ⟨dualPointAction D (φ p) y, ?_⟩
  rw [← blockShift_conj, hy]
  simp only [mul_assoc]
  exact congrArg (fun a => blockShift D p * (g * a))
    (((hc w).map (blockShift D)).inv_left.inv_right.symm.eq)

section Matrix

variable (D : BasedDatum.{0,0,0}) {Q : Type} [Group Q] [Fintype Q] [DecidableEq Q]
  (φ : Q →* basedAutomorphisms D.datum D.base) (s : Field.absoluteGaloisGroup F →* Q)

private theorem blockNormalizes (p : Q) (hc : ∀ σ, Commute p (s σ)) :
    (Coordinates.mk (lgroup D φ s) (blockShift D p) : Coordinates F).Normalizes := by
  let T : TwistedMatrixLGroup Γ := {
    toMatrixLGroup := lgroup D φ s
    twist := blockShift D p
    twist_conj := shift_conj D φ s p hc
    twist_conj_inv := by
      have h := shift_conj D φ s p⁻¹ (fun w => (hc w).inv_left)
      rw [map_inv, ← show (blockShift D p, (1 : Γ))⁻¹ = ((blockShift D p)⁻¹, 1) by
        simp only [Prod.inv_mk, inv_one], inv_inv] at h
      exact h }
  intro W _ _ π
  let U := T.weilPullback π.toMonoidHom
  refine ⟨?_, U.twist_conj, U.twist_conj_inv⟩
  exact ⟨continuous_const, fun _ => (Data.center U.toMatrixLGroup).one_mem, fun _ _ _ => by simp⟩

/-- Correct the block shift by the inverse Weyl factor in the star action. -/
private theorem correctedLift (σ : Γ) (a : D.datum.Aut) (w : D.datum.weylGroup)
    (hw : w.val * a = (φ (s σ)).val) :
    ∃ g : ComplexGL (bigN D (Q := Q)), (g, σ) ∈ lgroupCarrier D φ s ∧
      ∀ z : DualTorus D, g * rep D φ (dualSection D z) * g⁻¹ =
        rep D φ (dualSection D (dualAction D a z)) := by
  obtain ⟨x, hx, he⟩ := (exists_conj_iff_weyl D φ (w.val⁻¹).coweightEquiv).mpr
    ⟨w.val⁻¹, inv_mem w.2, fun _ => rfl⟩
  refine ⟨x * blockShift D (s σ), ?_, fun z => ?_⟩
  · rwa [mem_lgroupCarrier, mul_inv_cancel_right]
  · rw [conj_mul_conj, blockShift_conj, dualPointAction_section, he]
    apply congrArg (fun y => rep D φ (dualSection D y))
    refine MonoidHom.ext fun ν => ?_
    induction ν using Multiplicative.rec with
    | ofAdd y =>
      change z (Multiplicative.ofAdd ((φ (s σ)).val.coweightEquiv
        ((w.val⁻¹).coweightEquiv y))) = z (Multiplicative.ofAdd (a.coweightEquiv y))
      rw [← coweightEquiv_mul_apply, ← hw, inv_mul_cancel_left]

private theorem matrixTorus :
    let L := lgroup D φ s
    let j : DualTorus D →* ComplexGL L.n := (rep D φ).comp (dualSection D)
    Function.Injective j ∧ j.range ≤ L.dual ∧
    (∃ (p : ComplexGL L.n) (m : Fin L.n → D.Y), ∀ z,
      (p * j z * p⁻¹).val = Matrix.diagonal (fun i => (z (Multiplicative.ofAdd (m i)) : ℂ))) ∧
    L.dual ⊓ Subgroup.centralizer (j.range : Set (ComplexGL L.n)) = j.range := by
  intro L j
  have hd : L.dual = (rep D φ).range := lgroup_dual _ _ s
  refine ⟨(rep_injective D φ).comp (dualSection_injective D), ?_,
    ⟨1, torusWeight D φ, fun z => ?_⟩, ?_⟩
  · rw [hd]
    rintro _ ⟨z, rfl⟩
    exact ⟨dualSection D z, rfl⟩
  · rw [one_mul, inv_one, mul_one]
    exact rep_dualSection_val D φ z
  · rw [hd]
    exact rep_range_inf_centralizer D φ

end Matrix

variable [NumberField F]

section Pinned

variable {C : Component F} {d : GaloisPinningData F (AlgebraicClosure F) C.G} {θ : C.G ≅ C.G}
  (B : Blocks d θ)

private theorem open_kernel : ∃ U : Subgroup Γ, IsOpen (U : Set Γ) ∧ U ≤ B.q.ker := by
  obtain ⟨E, hE, he⟩ := starActionContinuity F K C.G d
  refine ⟨E.fixingSubgroup, IntermediateField.fixingSubgroup_isOpen E, ?_⟩
  intro σ hσ
  apply B.kernel
  exact (he σ fun x hx => (IntermediateField.mem_fixingSubgroup_iff E σ).mp hσ x hx).2

variable (h : IsMaximalTorus d.inclusion)

private abbrev pinnedEmbedding : TorusDualPoints (choice C d h) →* ComplexGL B.coordinates.L.n :=
  (rep (pinningDatum d) B.φ).comp (dualSection (pinningDatum d))

private theorem pinnedRoots (ν : (choice C d h).lattice K) :
    IsDualRoot (choice C d h) B.coordinates.L (pinnedEmbedding B h) ν ↔
      ν ∈ Set.range d.rootDatum.coroot := by
  unfold IsDualRoot
  rw [show B.coordinates.L.dual = (rep (pinningDatum d) B.φ).range from lgroup_dual _ _ B.q]
  exact isDualRoot_iff (pinningDatum d) B.φ ν

private theorem pinnedDual : IsDualEmbedding (choice C d h) B.coordinates.L (pinnedEmbedding B h) := by
  obtain ⟨hinj, hrange, hdiag, hcent⟩ := matrixTorus (pinningDatum d) B.φ B.q
  refine ⟨hinj, hrange, hdiag, hcent,
    ⟨d.isConnectedReductive, d.rootIndex, d.finiteRootIndex, d.rootDatum,
      d.isRootDatum, d.isReduced, Set.ext fun ν => (pinnedRoots B h ν).symm⟩, ?_⟩
  intro σ
  obtain ⟨w, hw⟩ := d.exists_weyl_mul_galoisAction_eq_starAction σ
  exact correctedLift (pinningDatum d) B.φ B.q σ (d.galoisAction σ) w (by rw [B.star]; exact hw)

/-- Transposing the character action for the inverse automorphism gives the
cocharacter action used in dual pullback. -/
private theorem pinnedCompare : SelfComparison (choice C d h) B.coordinates.L (pinnedEmbedding B h) := by
  intro p
  let a := choice C d h
  have hi : (∃ n, a.IsConjugationComparison K a n p) ↔
      ∃ n, a.IsConjugationComparison K a n p.symm :=
    ⟨fun ⟨_, hn⟩ => ⟨_, hn.symm⟩, fun ⟨_, hn⟩ => ⟨_, hn.symm⟩⟩
  rw [show B.coordinates.L.dual = (rep (pinningDatum d) B.φ).range from lgroup_dual _ _ B.q]
  refine hi.trans ((exists_normalizing_iff d.toSplitPinning p.symm).trans ?_)
  refine Iff.trans ?_ (exists_conj_iff_weyl (pinningDatum d) B.φ
    (cocharacterLattice.congr p).toIntLinearEquiv).symm
  exact exists_congr fun w => and_congr_right fun _ =>
    weightMap_iff_coweightMap d.isRootDatum.1 d.isRootDatum.1 w p.symm

end Pinned

/-- Extend by torus transport, taking the matching of the reference choice
with itself to be the identity. -/
private theorem extendAt {G : GroupScheme (Spec (CommRingCat.of F))} {a : Choice F G}
    {L : MatrixLGroup Γ} {j : TorusDualPoints a →* ComplexGL L.n}
    (hj : IsDualEmbedding a L j) (hc : SelfComparison a L j)
    (hclosed : IsClosed (L.group : Set (ComplexGL L.n × Γ)))
    (hsection : ∃ s : Γ →* ComplexGL L.n, Continuous s ∧ ∀ σ, (s σ, σ) ∈ L.group)
    (halg : L.Algebraic)
    (hred : ∀ N : Subgroup L.dual, N.Normal →
      (∀ g ∈ N, IsNilpotent (g.val.val - 1)) → N = ⊥) :
    ∃ M : DualModel F G L, M.embed a = j := by
  classical
  let φ := Iso.refl ((GroupScheme.baseChange (algebraBaseMap F K)).obj G)
  have hφ : IsInnerGeometric K φ := by
    intro σ
    refine ⟨1, ?_⟩
    dsimp only [φ]
    rw [Iso.refl_hom, innerIso_one_hom, Category.id_comp, CategoryTheory.Functor.map_id,
      Category.id_comp, Iso.inv_hom_id]
  choose t₀ ht₀ using fun b : Choice F G => exists_matchesTori a b φ
  let t := Function.update t₀ a (Iso.refl _)
  have ta : t a = Iso.refl _ := Function.update_self _ _ _
  have ht (b : Choice F G) : MatchesTori K a b φ (t b) := by
    by_cases h : b = a
    · subst b
      rw [ta]
      unfold MatchesTori
      rw [show φ.hom = 𝟙 _ from rfl, Category.comp_id]
      exact ⟨1, Choice.isConjugationComparison_refl K a⟩
    · rw [show t b = t₀ b from Function.update_of_ne h _ _]
      exact ht₀ b
  let e (b : Choice F G) : a.lattice K ≃+ b.lattice K := cocharacterLattice.congr (t b)
  refine ⟨⟨hclosed, hsection, halg, hred,
    fun b => j.comp (pull (a := a) (b := b) (e b)).toMonoidHom, ?_, ?_⟩, ?_⟩
  · intro b
    refine embedding_pull (b := b) hj hc (MonoidHom.id _) (e b) (datum_of_matching (ht b)) ?_
    intro σ
    obtain ⟨t', ht', hσ⟩ := (ht b).exists_galois hφ σ
    refine ⟨t' ≪≫ (t b).symm, ht'.symm.exists_isConjugationComparison (ht b).symm, fun ν => ?_⟩
    change torusAction b σ (ν ≫ (t b).hom) =
      (torusAction a σ ν ≫ (t' ≪≫ (t b).symm).hom) ≫ (t b).hom
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact hσ ν
  · intro b c q
    refine (comparison_iff (ht b) (ht c) q).trans (compare_pull hc (e b) (e c) _ q ?_)
    intro ν
    change (ν ≫ (t b ≪≫ q ≪≫ (t c).symm).hom) ≫ (t c).hom = (ν ≫ (t b).hom) ≫ q.hom
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  · refine MonoidHom.ext fun z => congrArg j (MonoidHom.ext fun ν => ?_)
    change z (Multiplicative.ofAdd (ν.toAdd ≫ (t a).hom)) = z ν
    rw [ta, Iso.refl_hom, Category.comp_id, ofAdd_toAdd]

/-- Move from the selected component to the adjoined quasi-split component,
then localize the latter using the specified closure maps. -/
private theorem starModels (H : GlobalKGroup F) (i : H.Index) (τ : GlobalQuasiSplitTwist H)
    (U : Coordinates F) (M : DualModel F (H.component i).G U.L) : Models H τ U := by
  obtain ⟨f, -, -⟩ := τ.isClass
  obtain ⟨Mstar⟩ := model_of_frame f (some i) none M
  refine ⟨⟨Mstar⟩, fun v => ?_⟩
  have l := (τ.enlargedMap v).component none
  rw [τ.star_index v] at l
  exact local_model l (H.localization v).closure Mstar

private theorem modelInBlocks {G : GroupScheme (Spec (CommRingCat.of F))} {a : Choice F G}
    (D : BasedDatum.{0,0,0}) {Q : Type} [Group Q] [Fintype Q] [DecidableEq Q]
    (φ : Q →* basedAutomorphisms D.datum D.base) (s : Γ →* Q)
    (ho : ∃ U : Subgroup Γ, IsOpen (U : Set Γ) ∧ U ≤ s.ker)
    {j : TorusDualPoints a →* ComplexGL (lgroup D φ s).n}
    (hj : IsDualEmbedding a (lgroup D φ s) j) (hc : SelfComparison a (lgroup D φ s) j) :
    ∃ M : DualModel F G (lgroup D φ s), M.embed a = j :=
  extendAt hj hc (lgroup_closed D φ s ho) (lgroup_section D φ s ho)
    (lgroup_algebraic D φ s) (lgroup_reductive D φ s)

/-- One finite block realization gives all the dual models with the prescribed
embedding of the pinned torus on the original component. -/
theorem models : ModelsStatement := by
  intro F _ _ H i τ d θ B
  have h := Endoscopy.Rigid.galoisPinning_isMaximalTorus d
  obtain ⟨M, he⟩ := modelInBlocks (pinningDatum d) B.φ B.q (open_kernel B)
    (a := choice (H.component i) d h) (j := pinnedEmbedding B h)
    (pinnedDual B h) (pinnedCompare B h)
  refine ⟨blockNormalizes (pinningDatum d) B.φ B.q B.p B.commute,
    starModels H i τ B.coordinates M, h, M, he, fun ν => ?_⟩
  exact (congrArg (fun j => IsDualRoot (choice (H.component i) d h) B.coordinates.L j ν)
    he).to_iff.trans (pinnedRoots B h ν)

end Langlands.Stabilization.Descent.ParticularDual
