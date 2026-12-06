import Langlands.HarmonicAnalysis.UnitConjugation.CenterOrthogonalDistributions
import Langlands.HarmonicAnalysis.UnitConjugation.SubgroupFourierStabilityFromOffCone

/-! # Subgroup orbital vanishing on the trace complement of the center -/

noncomputable section

namespace Langlands.HarmonicAnalysis.UnitConjugation

open MeasureTheory Module QuotientIntegration

universe u v

section Vanishing

variable {F : Type u} [Field F] [TopologicalSpace F] [CharZero F]
  {A : Type v} [Ring A] [Algebra F A] [FiniteDimensional F A] [IsSemisimpleRing A]
  [TopologicalSpace A] [IsTopologicalRing A] [IsModuleTopology F A]
  [MeasurableSpace Aˣ] [BorelSpace Aˣ]

variable (F) in
/-- A test on the trace complement has subgroup orbital vanishing if every product extension
against a central test has regular subgroup orbital vanishing on the algebra. -/
def CenterOrthogonalSubgroupVanishing (Γ : Subgroup Aˣ)
    (β : SchwartzBruhat (centerOrthogonal F A)) : Prop :=
  ∀ α : SchwartzBruhat (centerSubmodule F A),
    RegularSubgroupOrbitalVanishing F Γ (extendTest α β)

/-- Restriction to the trace complement preserves regular subgroup orbital vanishing. -/
theorem RegularSubgroupOrbitalVanishing.centerOrthogonalSubgroupVanishing_restrict
    [T2Space A] {Γ : Subgroup Aˣ} {f : SchwartzBruhat A}
    (hf : RegularSubgroupOrbitalVanishing F Γ f) :
    CenterOrthogonalSubgroupVanishing F Γ (restrictCenterOrthogonal f) := by
  intro α X hX
  obtain ⟨Z, Y, rfl⟩ : ∃ (Z : centerSubmodule F A) (Y : centerOrthogonal F A),
      X = (Y : A) + Z :=
    ⟨_, _, by rw [add_comm]; exact (centerDecomposition_symm_add X).symm⟩
  have hZ : ∀ W : A, W * Z = Z * W := (Subalgebra.mem_center_iff (R := F)).1 Z.2
  have hY : (Y : A) ∈ regularSet F A := (add_central_mem_regularSet_iff hZ _).1 hX
  have hOrbit (g : Aˣ) : ((g⁻¹ : Aˣ) : A) * Y * (g : A) + Z =
      ((g⁻¹ : Aˣ) : A) * ((Y : A) + Z) * (g : A) := by
    rw [mul_add, add_mul, mul_assoc ((g⁻¹ : Aˣ) : A) Z, ← hZ (g : A), ← mul_assoc,
      Units.inv_mul, one_mul]
  change SubgroupOrbitalVanishingAt Γ ((Y : A) + Z) (extendTest α (restrictCenterOrthogonal f))
  rw [subgroupOrbitalVanishingAt_iff_of_homeomorph (X := (Y : A)) (X' := (Y : A) + Z)
    (Homeomorph.addRight (Z : A)) hOrbit]
  · change SubgroupOrbitalVanishingAt Γ (Y : A)
      (translateTest (Z : A) (extendTest α (restrictCenterOrthogonal f)))
    rw [translateTest_extendTest]
    have hI : orbitalIntegrand (Y : A) (extendTest (translateTest Z α) (restrictCenterOrthogonal f)) =
        orbitalIntegrand (Y : A) ((translateTest Z α) 0 • f) := by
      funext q
      induction q using Quotient.inductionOn with
      | h g =>
          rw [orbitalIntegrand_mk, orbitalIntegrand_mk]
          have hmem : ((g⁻¹ : Aˣ) : A) * Y * (g : A) =
              ((centerOrthogonalConj g⁻¹ Y : centerOrthogonal F A) : A) := by
            rw [centerOrthogonalConj_apply_coe, inv_inv]
          rw [hmem, extendTest_apply_coe, restrictCenterOrthogonal_apply]
          rfl
    intro _ _ μG _ μH _ _ ν hν hconv
    rw [subgroupOrbitalDistribution_apply, hI]
    change subgroupOrbitalDistribution (Y : A) Γ ν hconv ((translateTest Z α) 0 • f) = 0
    rw [map_smul, hf (Y : A) hY μG μH ν hν hconv, smul_zero]

variable (F) in
/-- The trace-complement tests with subgroup orbital vanishing form a complex submodule. -/
def centerOrthogonalSubgroupVanishingSubmodule (Γ : Subgroup Aˣ) :
    Submodule ℂ (SchwartzBruhat (centerOrthogonal F A)) where
  carrier := {β | CenterOrthogonalSubgroupVanishing F Γ β}
  zero_mem' := by
    intro α X _ _ _ _ _ _ _ _ ν _ hconv
    rw [map_zero, map_zero]
  add_mem' := by
    intro β γ hβ hγ α X hX _ _ μG _ μH _ _ ν hν hconv
    rw [map_add, map_add, hβ α X hX μG μH ν hν hconv, hγ α X hX μG μH ν hν hconv, add_zero]
  smul_mem' := by
    intro c β hβ α X hX _ _ μG _ μH _ _ ν hν hconv
    rw [map_smul, map_smul, hβ α X hX μG μH ν hν hconv, smul_zero]

/-- Scalar dilation preserves subgroup orbital vanishing on the trace complement. -/
theorem CenterOrthogonalSubgroupVanishing.scalarDilation
    {Γ : Subgroup Aˣ} {β : SchwartzBruhat (centerOrthogonal F A)}
    (hβ : CenterOrthogonalSubgroupVanishing F Γ β) (s : Fˣ) :
    CenterOrthogonalSubgroupVanishing F Γ (scalarDilation s β) := by
  intro α
  have h := (hβ (UnitConjugation.scalarDilation s⁻¹ α)).scalarDilation s
  rw [scalarDilation_extendTest] at h
  have hα : UnitConjugation.scalarDilation s (UnitConjugation.scalarDilation s⁻¹ α) = α := by
    ext Z
    rw [scalarDilation_apply, scalarDilation_apply, inv_inv, smul_smul, mul_inv_cancel, one_smul]
  rwa [hα] at h

end Vanishing

/-- Off-cone density and local summability on regular subgroup orbits yield Fourier stability
of subgroup orbital vanishing on the trace complement. -/
def SubgroupCenterOrthogonalFourierStabilityStatement : Prop :=
  LieAlgebraSubgroupDensityOffCentralNilpotentStatement.{u, v} →
    ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
      [CharZero F] (A : Type v) [Ring A] [Algebra F A] [FiniteDimensional F A] [IsSemisimpleRing A],
      Subalgebra.center F A ≠ ⊤ →
      (∀ X ∈ regularSet F A, SubgroupOrbitalFourierRegularityAt F A X) →
      (∀ (B : Type v) [Ring B] [Algebra F B] [FiniteDimensional F B] [IsSemisimpleRing B],
        finrank F B < finrank F A → SubgroupRegularOrbitalDensityFor F (A := B)) →
      ∀ [TopologicalSpace A] [IsModuleTopology F A] [MeasurableSpace Aˣ] [BorelSpace Aˣ],
        haveI := IsModuleTopology.isTopologicalRing F A
        ∀ (Γ : Subgroup Aˣ), IsOpen (Γ : Set Aˣ) → Γ.FiniteIndex → commutator Aˣ ≤ Γ →
          ∀ [MeasurableSpace (centerOrthogonal F A)] [BorelSpace (centerOrthogonal F A)]
            (ψ : UnitaryAdditiveCharacter F) (μV : AdditiveHaarMeasure (centerOrthogonal F A))
            (β : SchwartzBruhat (centerOrthogonal F A)),
            CenterOrthogonalSubgroupVanishing F Γ β →
              CenterOrthogonalSubgroupVanishing F Γ (centerOrthogonalFourier ψ μV β)

theorem subgroupCenterOrthogonalFourierStability :
    SubgroupCenterOrthogonalFourierStabilityStatement.{u, v} := by
  intro hOff F _ _ _ _ _ A _ _ _ _ hA hReg ih _ _ _ _
  let : IsTopologicalRing A := IsModuleTopology.isTopologicalRing F A
  let : T2Space A := t2Space_of_finiteDimensional F A
  let : MeasurableSpace A := borel A
  let : BorelSpace A := ⟨rfl⟩
  let : MeasurableSpace (centerSubmodule F A) := borel _
  let : BorelSpace (centerSubmodule F A) := ⟨rfl⟩
  intro Γ hΓ hfin hcomm _ _ ψ μV β hβ
  obtain ⟨α, _, hα⟩ := exists_centerBump (F := F) (A := A)
  let μz : Measure (centerSubmodule F A) := Measure.addHaar
  have hFourier := subgroupFourierStabilityFromOffCone hOff F A hA hReg ih Γ hΓ hfin hcomm
    ψ (traceFormPairing F A) isInvariantPairing_traceFormPairing
    (productHaar μz μV) (extendTest α β) (hβ α)
  have hRestr := RegularSubgroupOrbitalVanishing.centerOrthogonalSubgroupVanishing_restrict hFourier
  rw [restrict_fourier_extendTest] at hRestr
  have hRescale := (centerOrthogonalSubgroupVanishingSubmodule F Γ).smul_mem
    (∫ z, α z ∂μz)⁻¹ hRestr
  change CenterOrthogonalSubgroupVanishing F Γ _ at hRescale
  rwa [inv_smul_smul₀ (hα μz)] at hRescale

end Langlands.HarmonicAnalysis.UnitConjugation
