import Langlands.Stabilization.Ordinary.Spectral.StripForms
import Langlands.Stabilization.Ordinary.Spectral.UnitaryTuple

/-! # Isolating the discrete estimate in the invariant expansion -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

open MeasureTheory
open scoped Classical
open Langlands.Global Langlands.Stabilization.Geometric Langlands.TraceFormula.Ordinary

namespace Langlands.Stabilization.Ordinary.Spectral

open Multiplier LeviSystem LeviInputs.Level

attribute [local instance] GlobalInput.affineHom GlobalInput.affine GlobalInput.finiteType
  RationalTest.component_affine RationalTest.component_finiteType DiscreteComponent.haar
  Langlands.TraceFormula.Ordinary.componentAffineHom Langlands.TraceFormula.Ordinary.componentFintype

universe w u v z
variable {F : Type} [Field F] [NumberField F] {V W : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [Group W] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {ρ : W →* V ≃ₗᵢ[ℝ] V} {r t : ℝ}

namespace UnitaryExpansion

variable {S : LeviSystem F} {B : LeviInputs S} {L : B.Level} [∀ M, MeasurableSpace (L.Rep.{0} M)]
  {Q : B.Spectra.{u}} (E : UnitaryExpansion.{w,u,v} L Q t)

/-- Scalar action on the proper inducing measures, and domination for the
proper invariant weighted characters against their own spectral measures. -/
structure ProperBounds (ρ : W →* V ≃ₗᵢ[ℝ] V) (r : ℝ) (f : L.Tests S.ambient)
    (a : (V → ℂ) → L.Tests S.ambient) : Prop where
  induced : ∀ M, M ≠ S.ambient → ∀ N : ℝ, 0 < N → ∀ g, BoundedTest ρ N g →
    ∀ᵐ π ∂E.families.induced (S.le_ambient M), ∃ y : HermitianStrip ρ r,
      E.ops.ordinary S.ambient π (a g) = E.ops.ordinary S.ambient π f * laplace g y.z
  weighted : ∀ M, M ≠ S.ambient → ∃ c : L.Rep M → ℝ,
    Integrable (fun π => ‖spectralCoefficient E.outside M π‖ * c π) (E.families.spectralMeasure M) ∧
    ∀ N : ℝ, 0 < N → ∀ g, BoundedTest ρ N g → ∀ U : ℝ, 0 < U →
      (∀ y : HermitianStrip ρ r, ‖laplace g y.z‖ ≤ U) → ∀ᵐ π ∂E.families.spectralMeasure M,
        ‖invariantCharacter E.ops M π (a g)‖ ≤ c π * U

namespace ProperBounds

variable {E} {f : L.Tests S.ambient} {a : (V → ℂ) → L.Tests S.ambient}
  (h : E.ProperBounds ρ r f a)

include h in
theorem induced_mem : (fun g => E.induced (a g)) ∈ stripForms ρ r := by
  let T (M : S.Levi) (g : V → ℂ) :=
    IntertwiningComparison.pairIntegral E.outside E.ops (a g) M S.ambient
  have hm (M : S.Levi) (hM : M ≠ S.ambient) : T M ∈ stripForms ρ r := by
    have hi := ((E.compare S.ambient f).comparison.branch M S.ambient (S.le_ambient M)
      le_rfl).integrable
    simp only [SpectralOperators.weighted_self] at hi
    unfold T IntertwiningComparison.pairIntegral
    simp only [dite_eq_left (S.le_ambient M), weightedTerm, dite_eq_left le_rfl,
      CharacterData.values, SpectralOperators.weighted_self]
    apply stripForms.integral_scalar hi
    intro N hN g hg
    filter_upwards [h.induced M hM N hN g hg] with π hπ
    obtain ⟨y, hy⟩ := hπ
    exact ⟨y, by rw [hy, mul_assoc]⟩
  have hs : (∑ M ∈ Finset.univ.erase S.ambient, S.weight S.ambient M • T M) ∈ stripForms ρ r :=
    Submodule.sum_mem _ fun M hM => Submodule.smul_mem _ _ (hm M (Finset.mem_erase.mp hM).1)
  exact stripForms.congr hs (fun _ _ _ _ => by
    simp only [UnitaryExpansion.induced, T, Finset.sum_apply, Pi.smul_apply, smul_eq_mul])

include h in
theorem weighted_mem : (fun g => E.weighted (a g)) ∈ stripForms ρ r := by
  let T (M : S.Levi) (g : V → ℂ) := ∫ π,
    spectralCoefficient E.outside M π * invariantCharacter E.ops M π (a g)
      ∂E.families.spectralMeasure M
  have hm (M : S.Levi) (hM : M ≠ S.ambient) : T M ∈ stripForms ρ r := by
    obtain ⟨c, hc, hb⟩ := h.weighted M hM
    apply stripForms.integral hc
    intro N hN g hg U hU hu
    filter_upwards [hb N hN g hg U hU hu] with π hπ
    rw [norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left hπ (norm_nonneg _)
  have hs : (∑ M ∈ Finset.univ.erase S.ambient, S.weight S.ambient M • T M) ∈ stripForms ρ r :=
    Submodule.sum_mem _ fun M hM => Submodule.smul_mem _ _ (hm M (Finset.mem_erase.mp hM).1)
  exact stripForms.congr hs (fun _ _ _ _ => by
    simp only [UnitaryExpansion.weighted, T, Finset.sum_apply, Pi.smul_apply, smul_eq_mul])

end ProperBounds
end UnitaryExpansion

namespace UnitaryTuple

variable {G : GlobalKGroup F} {D : DiscreteSystem.{w} G} {L : D.Level}
  {I : InvariantTuple.{w,u,v} L} (U : UnitaryTuple.{w,u,v,z} I t)

/-- Bounds only on the two proper contributions, and compatibility of the
ordinary trace with the diagonal term on transformed tests. -/
def StripComparison (ρ : W →* V ≃ₗᵢ[ℝ] V) (r : ℝ) (f : L.Tests) (a : (V → ℂ) → L.Tests) : Prop :=
  letI := U.measurable
  (∀ i, (U.series i).ProperBounds ρ r (I.test i f) (fun g => I.test i (a g))) ∧
  ∀ N : ℝ, 0 < N → ∀ g, BoundedTest ρ N g → L.Estimated t (a g) ∧ U.TraceAt (a g)

variable {U} {f : L.Tests} {a : (V → ℂ) → L.Tests}

theorem StripComparison.difference (h : U.StripComparison ρ r f a) :
    (fun g => I.atRadius t (a g) - discreteAt D L t (a g)) ∈ stripForms ρ r := by
  let _ := U.measurable
  have hi : (∑ i : G.Index, fun g => (U.series i).induced (I.test i (a g))) ∈ stripForms ρ r :=
    Submodule.sum_mem _ fun i _ => (h.1 i).induced_mem
  have hw : (∑ i : G.Index, fun g => (U.series i).weighted (I.test i (a g))) ∈ stripForms ρ r :=
    Submodule.sum_mem _ fun i _ => (h.1 i).weighted_mem
  apply stripForms.congr (Submodule.add_mem _ hi hw)
  intro N hN g hg
  obtain ⟨he, ht⟩ := h.2 N hN g hg
  rw [U.expansion (a g) he ht]
  simp only [induced, weighted, Pi.add_apply, Finset.sum_apply]
  abel

/-- Only estimates on the positive radii enter the pointwise bound. -/
theorem pointwise_discrete (hf : Estimate ρ (fun t g => I.atRadius t (a g)))
    (hc : ∀ t : ℝ, 0 < t → ∃ U : UnitaryTuple.{w,u,v,z} I t, U.StripComparison ρ r f a) :
    ∃ k q, PointwiseEstimate ρ (fun t g => discreteAt D L t (a g)) k q := by
  obtain ⟨k, q, h⟩ := hf.pointwise
  refine ⟨k, max q r, h.of_difference ?_⟩
  intro t ht
  obtain ⟨U, hu⟩ := hc t ht
  exact hu.difference

end UnitaryTuple
end Langlands.Stabilization.Ordinary.Spectral
