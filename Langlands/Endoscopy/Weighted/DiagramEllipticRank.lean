import Langlands.Endoscopy.Weighted.LeviWeightRank
import Langlands.Endoscopy.Weighted.DiagramCoverComparison
import Langlands.Endoscopy.Weighted.InducedCenterIntersectionsProof

/-! # Split ranks from the elliptic Levi index of a diagram -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard CentralProjection ToralMonodromy Module InvariantCut InvariantCut.Characters

variable {D D' E A B : BasedDatum.{0,0,0}} {Γ Γ' : Type*} [Group Γ] [Group Γ']

theorem PlacedInduction.Twisted.leviIndex_fixed {Ω : Type} [Group Ω]
    {L : EndoscopicLifts (DualTorus D)} {P : PlacedInduction D Ω L} (hP : P.Twisted) :
    centerIndex L.fixedM L.M' = centerIndex L.M L.M' := by
  have hi := ((inducedCenterIntersections D Ω).2 L P hP).1
  have he : L.fixedM ⊓ L.M' = L.M ⊓ L.M' := by
    apply le_antisymm (inf_le_inf L.fixedM_le le_rfl)
    exact le_inf (hi.le.trans inf_le_left) inf_le_right
  unfold centerIndex
  rw [← Subgroup.inf_relIndex_right L.fixedM L.M', he, Subgroup.inf_relIndex_right]

namespace DiagramTorusMaps
variable (T : DiagramTorusMaps D D' E A B)

/-- The fixed dual center of the target Levi, pulled into the original dual
torus, has finite index over its intersection with the source Levi center. -/
def LeviElliptic (σ : Γ →* D.datum.Aut) (σ' : Γ' →* D'.datum.Aut)
    (M : Set D.I) (M' : Set D'.I) : Prop :=
  centerIndex ((originalSystem D σ).center M)
    (((originalSystem D' σ').center M').map (dualProjection (D := D') (E := D) T.π)) ≠ 0

theorem dualProjection_expWeight (x : D'.X) :
    dualProjection (D := D') (E := D) T.π (expWeight x) = expWeight (T.pull x) := by
  have h : D.datum.toLinearMap (T.pull x) = (D'.datum.toLinearMap x).comp T.π.toIntLinearMap :=
    LinearMap.ext (weightPull_pair (D := D) (D' := D') T.π.toIntLinearMap x)
  unfold expWeight
  rw [h]
  rfl

variable {T} {σ : Γ →* D.datum.Aut} {σ' : Γ' →* D'.datum.Aut}
  {M : Set D.I} {M' : Set D'.I}

theorem LeviElliptic.of_placed {Ω : Type} [Group Ω] {L : EndoscopicLifts (DualTorus D)}
    {P : PlacedInduction D Ω L} (hP : P.Twisted)
    (hs : L.fixedM = (originalSystem D σ).center M)
    (ht : L.M' = ((originalSystem D' σ').center M').map (dualProjection (D := D') (E := D) T.π)) :
    T.LeviElliptic σ σ' M M' := by
  rw [LeviElliptic, ← hs, ← ht, hP.leviIndex_fixed]
  exact L.levi_elliptic

private theorem pow_mem_centerIndex {U : Type*} [CommGroup U] (Z : Subgroup U)
    {Z' : Subgroup U} {x : U} (hx : x ∈ Z') : x ^ centerIndex Z Z' ∈ Z :=
  Z.pow_relIndex_mem hx

theorem LeviElliptic.pull_mem (he : T.LeviElliptic σ σ' M M') {x : D'.X}
    (hx : x ∈ leviWeights σ' M') : T.pull x ∈ leviWeights σ M := by
  apply (expWeight_pow_mem_iff σ M (T.pull x) he).mp
  apply pow_mem_centerIndex
  exact ⟨expWeight x, (expWeight_mem_iff σ' M' x).mpr hx, T.dualProjection_expWeight x⟩

/-- Pullback of invariant Levi weights through the diagram quotient. -/
def LeviElliptic.pullWeights (he : T.LeviElliptic σ σ' M M') :
    leviWeights σ' M' →ₗ[ℤ] leviWeights σ M :=
  (T.pull.comp (leviWeights σ' M').subtype).codRestrict _ fun x => he.pull_mem x.property

theorem LeviElliptic.pullWeights_injective (he : T.LeviElliptic σ σ' M M') :
    Function.Injective he.pullWeights := by
  intro x y h
  have h' : T.back (T.pull x.val) = T.back (T.pull y.val) :=
    congrArg T.back (congrArg Subtype.val h)
  rw [T.back_pull, T.back_pull] at h'
  have := HasUniqueDiv.of_isTorsionFree ℤ D'.X
  exact Subtype.ext (nsmul_right_injective T.quotient.positive.ne' h')

end DiagramTorusMaps

variable {T : DiagramTorusMaps D D' E A B} {σ : Γ →* D.datum.Aut} {σ' : Γ' →* D'.datum.Aut}
  {M : Set D.I} {V V' : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [NormedAddCommGroup V'] [InnerProductSpace ℝ V']
  [FiniteDimensional ℝ V'] {I J : Type} [Fintype I] [Fintype J]

namespace InvariantCut.Diagram
open GMFamily

theorem rank_of_elliptic [Finite σ.range] [Finite σ'.range]
    (e : V ≃ₗ[ℝ] RealCocharacters D) (e' : V' ≃ₗ[ℝ] RealCocharacters D')
    {H G : BasedDatum.{0,0,0}} {P : DiagramRootTable T} (C : DiagramAmbient P H G)
    {g : Γ} (hg : σ g = T.θ) (ha : CompatibleAction T σ σ' M)
    (he : T.LeviElliptic σ σ' M (targetRoots C M))
    (b : Basis I ℤ (lattice e σ M)) (c : Basis J ℤ (lattice e' σ' (targetRoots C M))) :
    Fintype.card I = Fintype.card J := by
  apply le_antisymm
  · rw [← finrank_inside e b, ← finrank_inside e' c]
    exact LinearMap.finrank_le_finrank_of_injective (push_injective e e' C hg ha)
  · rw [← finrank_eq_card_basis c, ← finrank_eq_card_basis b, ← rank_leviWeights σ M e,
      ← rank_leviWeights σ' (targetRoots C M) e']
    exact LinearMap.finrank_le_finrank_of_injective he.pullWeights_injective

end InvariantCut.Diagram

namespace DiagramCoverTori
open GMFamily
attribute [local instance] DiagramPinned.finiteStarImage

theorem rank_of_elliptic [Finite σ.range] {F K : Type} [Field F] [Field K] [Algebra F K]
    [IsGalois F K] {p a h b q r : DiagramPinned F K}
    (X : DiagramCoverTori D p a h b q r) (R : X.Rows) (l : X.StarLifts σ M)
    {g : Γ} (hg : σ g = X.θ) (he : X.maps.LeviElliptic σ p.starImage M (R.ambient ⁻¹' M))
    (e : V ≃ₗ[ℝ] RealCocharacters D) (s : Basis I ℤ (lattice e σ M))
    (c : Basis J ℤ (lattice (frameEquiv p.starImage) p.starImage
      (Diagram.targetRoots R.evaluations.ambient M))) : Fintype.card I = Fintype.card J := by
  have : Finite p.starImage.range :=
    Finite.of_surjective _ (MonoidHom.rangeRestrict_surjective p.starImage)
  refine Diagram.rank_of_elliptic e (frameEquiv p.starImage) R.evaluations.ambient hg
    l.compatible ?_ s c
  rw [R.targetRoots_eq]
  exact he

end DiagramCoverTori
end Langlands.Endoscopy.Weighted
