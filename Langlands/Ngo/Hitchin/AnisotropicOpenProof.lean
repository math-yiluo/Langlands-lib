import Langlands.Ngo.Hitchin.AnisotropicOpen
import Langlands.Ngo.Hitchin.ComponentSheavesProof
import Langlands.Ngo.Hitchin.PointedAnisotropicProof
import Langlands.AlgebraicGeometry.AlgebraicSpace.EtaleQuasiFinite
import StacksFrontier.AlgebraicGeometry.Morphisms.Integral.Dimension
import StacksFrontier.Topology.Dimension.DimensionLEOne

/-!
# The anisotropic open from the neutral stalks

The integral test for the neutral cocharacter quotient is independent of
which geometric point over a given parameter is used.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Representation
open Langlands.AlgebraicGeometry.EtaleRelationQuotient (germ)
open Langlands.AlgebraicGeometry.EtaleRelationQuotient renaming projection → quotientProjection
open Langlands.Topology (FrontierStratification)

universe u v

namespace Langlands.Ngo.Hitchin

/-- Over an algebraically closed field, every point of a scheme integral
or étale over the field is rational. -/
private theorem rationalPointAt {K : Type u} [Field K] [IsAlgClosed K] {Z : Scheme.{u}}
    (q : Z ⟶ Spec (CommRingCat.of K)) (hq : IsIntegralHom q ∨ Etale q) (z : Z) :
    ∃ t : Spec (CommRingCat.of K) ⟶ Z, t ≫ q = 𝟙 _ ∧ t (IsLocalRing.closedPoint K) = z := by
  rcases hq with hq | hq
  · have hdim : topologicalKrullDim Z ≤ 0 :=
      (topologicalKrullDim_le_of_isIntegralHom q).trans
        (topologicalKrullDim_zero_of_discreteTopology _)
    have hz := Stacks.Topology.Dimension.isClosed_singleton_of_topologicalKrullDim_le_zero hdim z
    have := isClosed_singleton_iff_isClosedImmersion.mp hz
    let i := Z.fromSpecResidueField z ≫ q
    have : IsIso (Spec.preimage i) := by
      rw [ConcreteCategory.isIso_iff_bijective]
      refine IsAlgClosed.ringHom_bijective_of_isIntegral _ ?_
      rw [← IsIntegralHom.SpecMap_iff, Spec.map_preimage]
      dsimp [i]
      infer_instance
    have : IsIso i := by
      rw [← Spec.map_preimage i]
      infer_instance
    refine ⟨inv i ≫ Z.fromSpecResidueField z, ?_, Scheme.fromSpecResidueField_apply z _⟩
    rw [Category.assoc]
    exact IsIso.inv_hom_id i
  · have := Langlands.AlgebraicGeometry.locallyQuasiFinite_of_etale q
    have := IsLocallyArtinian.of_locallyQuasiFinite q
    exact ⟨pointOfClosedPoint q z isClosed_singleton, pointOfClosedPoint_comp _ _ _,
      pointOfClosedPoint_apply _ _ _ _⟩

/-- Lift the given geometric point through a prescribed point of its fibre. -/
private theorem liftAtPoint {Y D : Scheme.{u}} (f : Y ⟶ D) (hf : IsIntegralHom f ∨ Etale f)
    {K : Type u} [Field K] [IsAlgClosed K] (s : Spec (CommRingCat.of K) ⟶ D)
    (y : Y) (hy : f y = s (IsLocalRing.closedPoint K)) :
    ∃ t : Spec (CommRingCat.of K) ⟶ Y, t ≫ f = s ∧ t (IsLocalRing.closedPoint K) = y := by
  obtain ⟨z, hz, _⟩ := Scheme.Pullback.exists_preimage_pullback y _ hy
  have hq : IsIntegralHom (pullback.snd f s) ∨ Etale (pullback.snd f s) := by
    rcases hf with hf | hf
    · exact Or.inl inferInstance
    · exact Or.inr inferInstance
  obtain ⟨t, ht, he⟩ := rationalPointAt _ hq z
  refine ⟨t ≫ pullback.fst f s, ?_, ?_⟩
  · rw [Category.assoc, pullback.condition, ← Category.assoc, ht, Category.id_comp]
  · exact (congrArg (pullback.fst f s) he).trans hz

/-- The germ map and the coinvariant projection present the same quotient. -/
private theorem finiteNeutralStalk {Y : Scheme.{u}} (S : FrontierStratification Y)
    {G : Type v} [Group G] [Finite G] {M : Type u} [AddCommGroup M]
    [Module.Free ℤ M] [Module.Finite ℤ M] (ρ : Representation ℤ G M)
    (F : S.Index → Subgroup G × Subgroup G) (hF : Monotone F)
    {K : Type u} [Field K] [IsAlgClosed K] (z : Spec (CommRingCat.of K) ⟶ Y) :
    letI := latticeAction ρ
    Finite (↑((Scheme.pointSmallEtale z).sheafFiber.obj
      (neutralComponentSheaf ρ (F ∘ S.label)) : AddCommGrpCat.{u}) : Type u) ↔
      VanishingInvariants M (F (S.label (z (IsLocalRing.closedPoint K)))) := by
  let p := F ∘ S.label
  let P := p (z (IsLocalRing.closedPoint K))
  have h := (componentSheaves Y S G M ρ (AlgebraicClosure ℚ) (fun _ => ⊥) F hF).1.2.2.1
  let U := Scheme.Etale.mk (𝟙 Y)
  let t : (Scheme.pointSmallEtale z).fiber.obj U := Over.homMk z (Category.comp_id z)
  obtain ⟨hsurj, hker⟩ := h K z U t
  let q := (germ (quotientProjection (neutralRelations ρ ∘ p)) z U t).hom
  have hq := Equiv.finite_iff (QuotientAddGroup.quotientKerEquivOfSurjective q hsurj).toEquiv
  change q.ker = neutralRelations ρ P at hker
  rw [hker] at hq
  let e := QuotientAddGroup.quotientKerEquivOfSurjective
    (Coinvariants.mk (ρ.comp P.2.subtype)).toAddMonoidHom (Coinvariants.mk_surjective _)
  exact hq.symm.trans ((Equiv.finite_iff e.toEquiv).trans
    (coinvariantFiniteness.{v, u, 0} G M ρ P.2).1)

/-- Geometric points detect equality of opens. -/
private theorem opens_eq_of_geometric {Y : Scheme.{u}} {U V : Y.Opens}
    (h : ∀ (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (CommRingCat.of K) ⟶ Y),
      s (IsLocalRing.closedPoint K) ∈ U ↔ s (IsLocalRing.closedPoint K) ∈ V) : U = V := by
  apply SetLike.ext
  intro y
  let K := AlgebraicClosure (Y.residueField y)
  let s := Spec.map (CommRingCat.ofHom (algebraMap (Y.residueField y) K)) ≫
    Y.fromSpecResidueField y
  have hs : s (IsLocalRing.closedPoint K) = y := Scheme.fromSpecResidueField_apply y _
  exact hs ▸ h K s

/-- The unique anisotropic open and its stratifications at all rational marks. -/
theorem anisotropicOpen : AnisotropicOpenStatement.{u, v} := by
  intro B₀ X₀ _ A₀ C₀ rs₀ a₀ J₀ J₀' D c hneutral k _ _ X _ A _ T C π _ rs _ a
    r _ _ G _ _ M _ _ _ ρ Mark P p S F hF hcomp
  let _ := latticeAction ρ
  obtain ⟨het, hcover, hdesc⟩ := pointedAnisotropic.{u, v, u} k X A T C π rs a
  let V := fun (x : Mark) (y : P x) => VanishingInvariants M (F x ((S x).label y))
  have hAt (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (CommRingCat.of K) ⟶ D.left)
      (x : Mark) (y : P x) (hy : r (p x y) = s (IsLocalRing.closedPoint K)) :
      Finite (componentsAt X₀ J₀' c s) ↔ V x y := by
    obtain ⟨t, ht, he⟩ := liftAtPoint r (.inl inferInstance) s (p x y) hy
    obtain ⟨z, hz, hyz⟩ := liftAtPoint (p x) (.inr (het x)) t y he.symm
    have hzs : z ≫ p x ≫ r = s :=
      (Category.assoc z (p x) r).symm.trans ((congrArg (· ≫ r) hz).trans ht)
    obtain ⟨e⟩ := hcomp x K z
    have h := (Equiv.finite_iff e).symm.trans (finiteNeutralStalk (S x) ρ (F x) (hF x) z)
    rw [hzs, hyz] at h
    exact h
  let L : Set D.left := {d | ∃ (x : Mark) (y : P x), r (p x y) = d ∧ V x y}
  have hL (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (CommRingCat.of K) ⟶ D.left) :
      s (IsLocalRing.closedPoint K) ∈ L ↔ Finite (componentsAt X₀ J₀' c s) := by
    constructor
    · rintro ⟨x, y, hy, hv⟩
      exact (hAt K s x y hy).mpr hv
    · intro hs
      obtain ⟨b, hb⟩ := r.surjective (s (IsLocalRing.closedPoint K))
      obtain ⟨x, y, rfl⟩ := hcover b
      exact ⟨x, y, hb, (hAt K s x y hb).mp hs⟩
  obtain ⟨U, hU, hstrata⟩ := hdesc D.left r L G M S F hF fun x K _ _ z =>
    (hL K (z ≫ p x ≫ r)).trans (hAt K _ x (z (IsLocalRing.closedPoint K)) rfl)
  have hani : IsAnisotropicOpen X₀ J₀ c U := by
    intro K _ _ s
    change s (IsLocalRing.closedPoint K) ∈ (U : Set D.left) ↔ _
    rw [hU]
    exact (hL K s).trans (hneutral K s).symm
  have huniq (W : D.left.Opens) (hW : IsAnisotropicOpen X₀ J₀ c W) : W = U :=
    opens_eq_of_geometric fun K _ _ s => (hW K s).trans (hani K s).symm
  refine ⟨⟨U, hani, huniq⟩, ?_⟩
  intro W hW
  rw [huniq W hW]
  exact hstrata

end Langlands.Ngo.Hitchin
