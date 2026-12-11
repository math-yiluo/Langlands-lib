import Langlands.Representation.RealReductive.UnitaryBlockTraceIdentityLimit
import Langlands.Representation.RealReductive.UnitaryBlockWeylNormalization

/-! # Harish-Chandra's orbital derivative limit on the unitary compact Cartan -/

noncomputable section

open Filter Langlands.Shimura MeasureTheory MeasureTheory.Measure Set
open scoped Classical ContDiff Matrix.Norms.Operator Topology

set_option autoImplicit false

namespace Langlands.RealReductive

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} {p : ι → ℕ}

local notation "U" a:max p:max => AlgebraInvolution.unitary (unitaryProductBlockAdjoint a p)

private theorem hasUnitaryBlockLieOrbitalIdentityLimit_of_traceDensity
    (a : ι → Fin n → ℂ) (c : ℝ) (hc : 0 < c)
    (η : Measure (U a p)) (ν : Measure (U a (definiteSignature ι n)))
    (hη : η.IsHaarMeasure) (hν : ν.IsHaarMeasure)
    (hηd : HasUnitaryProductBlockTraceDensity a p η c)
    (hνd : HasUnitaryProductBlockTraceDensity a (definiteSignature ι n) ν c) :
    HasUnitaryBlockLieOrbitalIdentityLimit a p η ν := by
  let : η.IsHaarMeasure := hη
  let : ν.IsHaarMeasure := hν
  have hscale := eq_smul_unitaryBlockTraceHaar_of_density a p η hc hηd
  have hmass : (ν univ).toReal = c * unitaryBlockDefiniteTraceMass a :=
    measureReal_unitaryBlockDefinite_univ a ν hc hνd
  intro F hF hS
  let Φ := unitaryBlockWeightedLieOrbital a p (unitaryBlockTraceHaar a p) F
  let Ψ := unitaryBlockWeightedLieOrbital a p η F
  let R : Set (UnitaryBlockAngles a) := {x | unitaryBlockLinearVandermonde a x ≠ 0}
  let L := 𝓝[R] (0 : UnitaryBlockAngles a)
  change (∀ j < Fintype.card (UnitaryBlockPositiveRoots a),
      IsBoundedUnder (· ≤ ·) L (fun x ↦ ‖iteratedFDeriv ℝ j Ψ x‖)) ∧
    Tendsto (unitaryBlockCollisionDerivative a Ψ) L
      (𝓝 ((-1 : ℂ) ^ unitaryBlockNoncompactRootCount a p * (unitaryBlockWeylRatio a p : ℂ) *
        unitaryBlockCollisionDerivative a (unitaryBlockLinearVandermonde a) 0 *
        (ν univ).toReal * F 0))
  have heq : Ψ = c • Φ := by
    funext x
    simp only [Ψ, Φ, hscale, unitaryBlockWeightedLieOrbital, unitaryBlockLieOrbitalIntegral,
      integral_smul_nnreal_measure, Pi.smul_apply, NNReal.smul_def, Real.coe_toNNReal _ hc.le]
    exact mul_smul_comm _ _ _
  have hD (j : ℕ) {x : UnitaryBlockAngles a} (hx : x ∈ R) :
      iteratedFDeriv ℝ j Ψ x = c • iteratedFDeriv ℝ j Φ x := by
    rw [heq, iteratedFDeriv_const_smul_apply
      ((contDiffAt_unitaryBlockWeightedLieOrbital a p (unitaryBlockTraceHaar a p) hx hF hS).of_le
        (by simp))]
  have hreg : ∀ᶠ x in L, x ∈ R := self_mem_nhdsWithin
  obtain ⟨hb, hlim⟩ := unitaryBlockTraceOrbital_identityLimit a p hF hS
  constructor
  · intro j _
    obtain ⟨C, hC⟩ := hb j
    refine ⟨‖c‖ * C, eventually_map.mpr ?_⟩
    filter_upwards [hreg, eventually_map.mp hC] with x hx hBx
    rw [hD j hx, norm_smul]
    exact mul_le_mul_of_nonneg_left hBx (norm_nonneg c)
  · have hslim : Tendsto (unitaryBlockCollisionDerivative a Ψ) L
        (𝓝 (c • (unitaryBlockTraceCollisionMass a p * F 0))) := by
      refine ((tendsto_const_nhds (x := c)).smul hlim).congr' ?_
      filter_upwards [hreg] with x hx
      change c • unitaryBlockCollisionDerivative a Φ x = unitaryBlockCollisionDerivative a Ψ x
      simp only [unitaryBlockCollisionDerivative, hD _ hx, _root_.smul_apply]
    rw [hmass]
    rw [unitaryBlockTraceCollisionMass_eq_weyl, Complex.real_smul] at hslim
    convert hslim using 1
    congr 1
    push_cast
    ring

/-- Harish-Chandra's orbital derivative limit for unitary compact Cartan subgroups. -/
theorem unitaryOrbitalDerivativeLimit (n : ℕ) (p : ι → ℕ) :
    UnitaryOrbitalDerivativeLimitStatement ι n p := by
  apply unitaryOrbitalDerivativeLimit_of_blockLieOrbitalIdentityLimit (p := p)
  exact hasUnitaryBlockLieOrbitalIdentityLimit_of_traceDensity (p := p)

end Langlands.RealReductive
