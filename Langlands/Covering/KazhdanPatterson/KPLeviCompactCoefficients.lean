import Langlands.Covering.KazhdanPatterson.KPLeviCyclicCoefficients
import Langlands.Analysis.EndomorphismPowerBound
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-! # Finite cyclic coefficients detected by a compact operator -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace Langlands.KazhdanPatterson
open Langlands.Analysis Submodule Module.End
open scoped InnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {H : Type} [Group H] {ρ : Representation ℂ H E} {v : E}

/-- A bounded operator commuting with all bounded intertwiners of the given action. -/
def InActionBicommutant (ρ : Representation ℂ H E) (B : E →L[ℂ] E) : Prop :=
  ∀ A : E →L[ℂ] E, (∀ g x, A (ρ g x) = ρ g (A x)) → ∀ x, B (A x) = A (B x)

/-- A finite-dimensional joint constraint suffices when one constraint is
preserved by the group and the other by all bounded intertwiners. -/
theorem HasFiniteCyclicCoefficients.of_joint_type (hn : ∀ g x, ‖ρ g x‖ = ‖x‖)
    (S X : Submodule ℂ E) (hs : IsClosed (S : Set E))
    (hi : ∀ g, ∀ x ∈ S, ρ g x ∈ S)
    (hx : ∀ A : E →L[ℂ] E, (∀ g x, A (ρ g x) = ρ g (A x)) → ∀ x ∈ X, A x ∈ X)
    (hf : FiniteDimensional ℂ ↥(S ⊓ X)) (hv : v ∈ S ⊓ X) : HasFiniteCyclicCoefficients ρ v := by
  have : CompleteSpace S := hs.completeSpace_coe
  let L : E →ₗ[ℂ] H → ℂ := LinearMap.pi fun g => (innerSL ℂ (ρ g v)).toLinearMap
  refine ⟨(S ⊓ X).map L, inferInstance, fun A hA => ?_⟩
  refine ⟨S.starProjection (A v), ⟨S.starProjection_apply_mem _,
    hx _ (starProjection_map_comm ρ hn hi) _ (hx A hA v hv.2)⟩, ?_⟩
  funext g
  change ⟪ρ g v, S.starProjection (A v)⟫_ℂ = _
  rw [← inner_starProjection_left_eq_right, starProjection_eq_self_iff.mpr (hi g v hv.1)]

/-- A joint eigenvector of a bounded factor and its compact product satisfies
finite coefficient dimension for the action generating that factor. -/
theorem HasFiniteCyclicCoefficients.of_factor (hn : ∀ g x, ‖ρ g x‖ = ‖x‖)
    {T B C : E →L[ℂ] E} (ht : IsCompactOperator T) (hb : InActionBicommutant ρ B)
    (hc : ∀ g x, C (ρ g x) = ρ g (C x)) (he : T = C ∘L B)
    {a b : ℂ} (ha : a ≠ 0) (hv : T v = a • v) (hw : B v = b • v) :
    HasFiniteCyclicCoefficients ρ v := by
  let S := (b • C - a • ContinuousLinearMap.id ℂ E).ker
  have hs (x : E) : x ∈ S ↔ b • C x = a • x := by
    change b • C x - a • x = 0 ↔ _
    exact sub_eq_zero
  let X := eigenspace B.toLinearMap b
  have hx (x : E) : x ∈ X ↔ B x = b • x := mem_eigenspace_iff
  have hm (x : E) (h : x ∈ X) : T x = b • C x := by
    rw [he, ContinuousLinearMap.comp_apply, (hx _).mp h, map_smul]
  have hvx : v ∈ X := (hx _).mpr hw
  refine .of_joint_type hn S X (ContinuousLinearMap.isClosed_ker _) ?_ ?_ ?_
    ⟨(hs v).mpr ((hm v hvx).symm.trans hv), hvx⟩
  · intro g x h
    rw [hs, hc, ← map_smul, (hs _).mp h, map_smul]
  · intro A hA x h
    rw [hx, hb A hA, (hx _).mp h, map_smul]
  · have : FiniteDimensional ℂ (eigenspace T.toLinearMap a) :=
      ContinuousLinearMap.finite_dimensional_eigenspace ht a ha
    apply Submodule.finiteDimensional_of_le (S₂ := eigenspace T.toLinearMap a)
    intro x h
    exact mem_eigenspace_iff.mpr ((hm x h.2).trans ((hs _).mp h.1))

variable {ι : Type} {G : ι → Type} [∀ i, Group (G i)]

/-- A nonzero compact symmetric operator factoring for each action into
an operator in its bicommutant followed by an operator in its commutant.
The first factors must commute with one another. -/
def HasCompactBlockTest (π : ∀ i, Representation ℂ (G i) E) : Prop :=
  ∃ (T : E →L[ℂ] E) (B C : ι → E →L[ℂ] E), T ≠ 0 ∧ IsCompactOperator T ∧
    T.IsSymmetric ∧ (∀ i, InActionBicommutant (π i) (B i)) ∧
    (∀ i g x, C i (π i g x) = π i g (C i x)) ∧ (∀ i, T = C i ∘L B i) ∧
    ∀ i j x, B i (B j x) = B j (B i x)

/-- One and the same nonzero vector has finite coefficient dimension for
every action in the family. -/
theorem HasCompactBlockTest.exists_finiteCoefficients {π : ∀ i, Representation ℂ (G i) E}
    (h : HasCompactBlockTest π) (hn : ∀ i g x, ‖π i g x‖ = ‖x‖) :
    ∃ v : E, v ≠ 0 ∧ ∀ i, HasFiniteCyclicCoefficients (π i) v := by
  obtain ⟨T,B,C,ht0,ht,hs,hb,hc,he,hcomm⟩ := h
  have ha : ∃ a : ℂ, HasEigenvalue T.toLinearMap a ∧ a ≠ 0 := by
    by_contra! h
    exact ht0 ((ContinuousLinearMap.eq_zero_of_forall_hasEigenvalue_eq_zero ht hs).mp h)
  obtain ⟨a,hval,ha⟩ := ha
  let W := eigenspace T.toLinearMap a
  have : FiniteDimensional ℂ W := ContinuousLinearMap.finite_dimensional_eigenspace ht a ha
  have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hval
  have hw (x : E) : x ∈ W ↔ T x = a • x := mem_eigenspace_iff
  have hi (i) (x : E) (hx : x ∈ W) : B i x ∈ W := by
    have htB : T (B i x) = B i (T x) := by
      rw [he i, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hb i _ (hc i)]
    rw [hw, htB, (hw _).mp hx, map_smul]
  let f (i) : Module.End ℂ W := (B i).toLinearMap.restrict (hi i)
  have hf (i j) : Commute (f i) (f j) := by
    apply LinearMap.ext
    intro x
    exact Subtype.ext (hcomm i j x)
  obtain ⟨v,hv,hvB⟩ := EndomorphismBound.exists_common_eigenvector f hf
  refine ⟨v.val, fun h => hv (Subtype.ext h), fun i => ?_⟩
  obtain ⟨b,hb'⟩ := hvB i
  exact .of_factor (hn i) ht (hb i) (hc i) (he i) ha ((hw _).mp v.property)
    (b := b) (congrArg Subtype.val hb')

end Langlands.KazhdanPatterson
