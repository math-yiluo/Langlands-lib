import Langlands.Covering.KazhdanPatterson.KPRootPowerCharacter
import Langlands.AllField.HarmonicAnalysis.ConductorSupplement
import Langlands.Group.GL.UpperBruhatFiltration

/-! # Euler factors and the local normalization of standard intertwiners -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (permutationInversions)

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- The inverse of the local Tate factor at the character itself. When `π` is
    a uniformizer, this is `1 - χ(π)` in the unramified case and `1` otherwise. -/
def kpInverseTateFactor (π : Fˣ) (χ : Fˣ →* ℂˣ) : ℂ := by
  classical
  exact if ∀ a ∈ FML.unitGroup F, χ a = 1 then 1 - (χ π : ℂ) else 1

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The inverse factor is nonzero throughout the rank-one convergence region. -/
theorem kpInverseTateFactor_ne_zero_of_norm_lt_one (π : Fˣ) (χ : Fˣ →* ℂˣ)
    (hχ : ‖(χ π : ℂ)‖ < 1) : kpInverseTateFactor π χ ≠ 0 := by
  classical
  unfold kpInverseTateFactor
  split
  · intro h
    have he := (sub_eq_zero.mp h).symm
    rw [he, norm_one] at hχ
    exact (lt_irrefl _ hχ)
  · exact one_ne_zero

/-- The conductor factor in the rank-one KP normalization, for the additive Haar mass
    `m` of the valuation ring and the positive half power of the residue cardinality. -/
def kpIntertwiningConductorScale (n : ℕ) (m : ℝ) (χ : Fˣ →* ℂˣ) (hχ : Continuous χ) : ℝ :=
  let T := LocalFieldData.ofInstances F
  let f := T.multiplicativeConductor ⟨χ, hχ⟩
  (Real.sqrt (LocalField.residueNormalizedAbsoluteValue F (n : F)))⁻¹ *
    Real.sqrt ((LocalField.residueCardinality F : ℝ) ^ f) * m⁻¹

/-- The product of reciprocal Euler factors used to regularize the scalar standard integral,
    indexed by positive roots sent to negative roots by `w`. -/
def kpIntertwiningRegularizingFactor {r : ℕ} (π : Fˣ) (w : Equiv.Perm (Fin r))
    (χ : Fin r → Fin r → Fˣ →* ℂˣ) : ℂ :=
  ∏ ij ∈ permutationInversions r w, kpInverseTateFactor π (χ ij.1 ij.2)

/-- The remaining scalar denominator after applying the regularizing factor,
    given by the reciprocal Euler factors at the norm-twisted root characters. -/
def kpIntertwiningNormalizingDenominator {r : ℕ} (π : Fˣ) (w : Equiv.Perm (Fin r))
    (χ : Fin r → Fin r → Fˣ →* ℂˣ) : ℂ :=
  kpIntertwiningRegularizingFactor π w (fun i j => kpAbsoluteValueCharacter F * χ i j)

end Langlands.KazhdanPatterson
