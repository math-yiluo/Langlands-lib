import Langlands.Representation.Archimedean.CoverCoefficientUniqueness
import Langlands.Representation.Archimedean.CoverJacquetFrobeniusCoefficient

/-! # Global coefficient identity for the compact Frobenius adjoint -/

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 150000

noncomputable section

open Function Langlands.Archimedean Langlands.LinearLieGroup MeasureTheory
open scoped ComplexConjugate InnerProductSpace TensorProduct

namespace Langlands.RealReductive.RealReductiveGroup.CoverJacquetEigenquotient

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}
  {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {p : E →* G} {hp : IsFiniteCentralCover p}
  {π : IrreducibleUnitaryHilbertRepresentation E (R.coverMaximalCompact p)}
  {P : ParabolicPair R} (d : CoverJacquetEigenquotient R p hp π P)
  [MeasurableSpace E] [BorelSpace E]
  (ν : Measure (R.coverMaximalCompact p)) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]
  (μ : Measure E) [μ.IsHaarMeasure] (hP : IsMinimalParabolicPair P)

local notation "V" => (R.coverCompactFinitePart p hp π : Type _)
local notation "D" => R.coverCompactFiniteLieAction p hp π
local notation "W" => (inducedFamilyKFinite p P d.inducing.action : Type _)
local notation "j" => R.coverCompactFiniteInclusion p hp π

/-- Pair a compact section with a translated Frobenius section using Haar measure. -/
def frobeniusTranslatedPairing (w : R.coverMaximalCompact p → d.inducing.Space)
    (g : E) (v : V) : ℂ :=
  ∫ k : R.coverMaximalCompact p,
    ⟪w k, (d.frobeniusSectionAt ν μ hP d.normalizedExponent v).val
      (g⁻¹ * (k : E))⟫_ℂ ∂ν

set_option maxHeartbeats 900000 in
/-- The compact pairing and the corresponding Hilbert coefficient agree
after an arbitrary translation in the covering group. -/
theorem frobeniusCoefficientDifference_eq_zero (hR : R.IsInnerType) (w : W) (g : E) :
    d.frobeniusCoefficientDifference ν μ hP w g = 0 := by
  obtain ⟨n, Y, s, hY, hs⟩ := R.exists_adapted_orthonormal_basis
  obtain ⟨W₀, hfin, hZ, hK, hgen⟩ :=
    R.coverCompactFinite_exists_stableGenerators p hp π ν μ hR P
      (P.isMinimal_iff_isMinimalParabolicPair.mpr hP)
  let : FiniteDimensional ℂ W₀ := hfin
  have hcas : R.casimir Y s ∈ R.envelopingCenter :=
    casimir_mem_envelopingCenter hY (fun i => (R.dagger_eq_smul_of_adapted hs i).1)
      (fun i => (R.dagger_eq_smul_of_adapted hs i).2)
  have hΔ : ∀ v ∈ W₀, R.laplacian D Y v ∈ W₀ := by
    intro v hv
    rw [laplacian_eq_lift_casimir_add D Y s, LinearMap.add_apply,
      R.lift_coverCompactFiniteLieAction]
    apply W₀.add_mem (hZ _ hcas v hv)
    rw [LinearMap.sum_apply]
    apply W₀.sum_mem
    intro i _
    rcases hs i with ⟨hi, _⟩ | ⟨_, hi⟩
    · simp [hi]
    · have hmem : (1 : ℂ) ⊗ₜ[ℝ] Y i ∈ R.kAlgebra :=
        Submodule.tmul_mem_baseChange_of_mem (1 : ℂ) hi
      rw [LinearMap.smul_apply, Module.End.mul_apply]
      exact W₀.smul_mem _ (hK _ hmem _ (hK _ hmem v hv))
  have hgen' : letI : Module (UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra) V :=
      Module.compHom V (UniversalEnvelopingAlgebra.lift ℂ D).toRingHom
    Submodule.span (UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra) (W₀ : Set V) = ⊤ := by
    let 𝔘 := UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra
    let Generates (ρ : 𝔘 →ₐ[ℂ] Module.End ℂ V) : Prop :=
      letI : Module 𝔘 V := Module.compHom V ρ.toRingHom
      Submodule.span 𝔘 (W₀ : Set V) = ⊤
    exact (congrArg Generates (R.lift_coverCompactFiniteLieAction p hp π)).mpr hgen
  exact R.coverCoefficient_eq_zero_of_compact hp Y (d.frobeniusCoefficientDifference ν μ hP w)
    D (d.continuous_frobeniusCoefficientDifference ν μ hP w)
    (fun x v X => d.hasDerivAt_frobeniusCoefficientDifference ν μ hP w v X x)
    W₀ hΔ hgen' P hP (fun k => LinearMap.ext
      (d.frobeniusCoefficientDifference_compact ν μ hP w · k)) g

/-- In the compact pairing with a compact-finite section, translating the
Frobenius section gives the matching translate of the Hilbert test vector. -/
theorem integral_inner_frobeniusSectionAt_translate (hR : R.IsInnerType)
    (w : W) (g : E) (v : V) :
    d.frobeniusTranslatedPairing ν μ hP w.val g v =
      ⟪j (d.frobeniusAdjoint ν μ hP w), π.action g (j v)⟫_ℂ := by
  have he := LinearMap.congr_fun (d.frobeniusCoefficientDifference_eq_zero ν μ hP hR w g) v
  rw [d.frobeniusCoefficientDifference_apply, LinearMap.zero_apply, sub_eq_zero] at he
  exact he

end Langlands.RealReductive.RealReductiveGroup.CoverJacquetEigenquotient
