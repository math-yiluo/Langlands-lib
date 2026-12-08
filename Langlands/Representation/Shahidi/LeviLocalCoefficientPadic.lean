import Langlands.Representation.Shahidi.LeviLocalCoefficientProperties
import Langlands.Representation.Shahidi.LeviJacquetCoordinateTransport

/-! # The Levi-normalized coefficient for the p-adic two-block induction -/

noncomputable section

namespace Langlands.PadicField.TopologicalData

open Langlands.Shahidi GeneralLinear MeasureTheory HarmonicAnalysis Whittaker
open LeviJacquetCoordinateTransport

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} (T : F.TopologicalData)

variable {m n : ℕ}
variable {V₁ V₂ : Type uV} [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
variable (π₁ : Representation ℂ (GeneralLinear (m + 1) F.Carrier) V₁)
  (π₂ : Representation ℂ (GeneralLinear (n + 1) F.Carrier) V₂)

variable [MeasurableSpace F.Carrier]

variable {T π₁ π₂}
variable {ψ : letI := T.topology; UnitaryAdditiveCharacter F.Carrier}
  {μ μJ : Measure (Matrix (Fin (n + 1)) (Fin (m + 1)) F.Carrier)}
  {μJ' : Measure (Matrix (Fin (m + 1)) (Fin (n + 1)) F.Carrier)}

/-- For fixed functionals, the local coefficient is unique. -/
theorem IsLeviShahidiLocalCoefficientFor.unique :
    letI := T.topology
    ∀ (_ : IsSmooth π₁) (_ : IsSmooth π₂) {ℓ₁ : V₁ →ₗ[ℂ] ℂ} {ℓ₂ : V₂ →ₗ[ℂ] ℂ}
      {C C' : RatFunc ℂ},
      T.IsLeviShahidiLocalCoefficientFor π₁ π₂ ψ μ μJ μJ' ℓ₁ ℓ₂ C →
      T.IsLeviShahidiLocalCoefficientFor π₁ π₂ ψ μ μJ μJ' ℓ₁ ℓ₂ C' → C = C' := by
  let := T.topology
  let := localCoefficientGammaTopologicalRing T
  let := T.leviTopologicalGroup (twoBlocks (m + 1) (n + 1) (Nat.add_one_pos m)
    (Nat.add_one_pos n))
  intro hπ₁ hπ₂ ℓ₁ ℓ₂ C C' h h'
  exact IsLeviLocalCoefficient.unique (T.leviCompactOpenCofinal _)
    (isSmooth_pairRepresentation _ _ hπ₁ hπ₂) T.residueCardinality_gt_one
    (hasCommonAdmissibleTruncations_leviUnipotent T (n + 1) (m + 1))
    (hasCommonAdmissibleTruncations_leviUnipotent T (m + 1) (n + 1)) h h'

/-- The local coefficient is unique. -/
theorem IsLeviShahidiLocalCoefficient.unique :
    letI := T.topology
    ∀ (_ : IsSmooth π₁) (_ : IsSmooth π₂) {C C' : RatFunc ℂ},
      T.IsLeviShahidiLocalCoefficient π₁ π₂ ψ μ μJ μJ' C →
      T.IsLeviShahidiLocalCoefficient π₁ π₂ ψ μ μJ μJ' C' → C = C' := by
  let := T.topology
  intro hπ₁ hπ₂ C C' h h'
  obtain ⟨⟨ℓ₁, hℓ₁, ℓ₂, hℓ₂, h₁, h₂⟩, hC⟩ := h
  exact IsLeviShahidiLocalCoefficientFor.unique hπ₁ hπ₂ (hC ℓ₁ hℓ₁ ℓ₂ hℓ₂ h₁ h₂)
    (h'.2 ℓ₁ hℓ₁ ℓ₂ hℓ₂ h₁ h₂)

section Literal

variable [MeasurableAdd₂ F.Carrier] [MeasurableMul F.Carrier] [μ.IsAddLeftInvariant]

/-- Equation (0.3) for `f ∈ I(s, π₁ ⊗ π₂)` in the convergence domain, read literally:
the generic relation at `f` with the functional `λ₁ ⊗ λ₂` on both sides holds exactly when
`c ≠ 0`, the Jacquet integral of `f` for `λ₁ ⊗ λ₂` stabilizes to `z`, the swapped Jacquet
integral of `A f ∈ I(-s, π₂ ⊗ π₁)` for `λ₂ ⊗ λ₁` stabilizes to `z'`, and `z' = c⁻¹ z`. -/
theorem satisfiesLeviLocalCoefficientEquation_shahidiSourceEval_iff
    (s : ℂ) (hμ : IsModulusScaling (Nat.add_one_pos m) (Nat.add_one_pos n)
      T.shahidiAbsoluteValue μ) :
    letI := T.topology
    letI := localCoefficientGammaTopologicalRing T
    ∀ (hπ₁ : IsSmooth π₁) (hπ₂ : IsSmooth π₂) (ℓ₁ : V₁ →ₗ[ℂ] ℂ) (ℓ₂ : V₂ →ₗ[ℂ] ℂ)
      (f : T.shahidiSourceDomain (Nat.add_one_pos m) (Nat.add_one_pos n) s π₁ π₂ μ) (c : ℂ),
      SatisfiesLeviLocalCoefficientEquation m n ψ
          (pairRepresentation (Nat.add_one_pos m) (Nat.add_one_pos n) π₁ π₂)
          (pairFunctional ℓ₁ ℓ₂) (pairFunctional ℓ₁ ℓ₂) μ μJ μJ'
          (T.shahidiSourceEval (Nat.add_one_pos m) (Nat.add_one_pos n) s π₁ π₂ f.val) c ↔
        c ≠ 0 ∧ ∃ z z' : ℂ,
          HasLeviJacquetIntegral m n ψ (pairFunctional ℓ₁ ℓ₂) μJ
            (T.shahidiSourceEval (Nat.add_one_pos m) (Nat.add_one_pos n) s π₁ π₂ f.val) z ∧
          HasLeviSwappedJacquetIntegral m n ψ (pairFunctional ℓ₂ ℓ₁) μJ'
            (T.shahidiTargetEval (Nat.add_one_pos m) (Nat.add_one_pos n) s π₁ π₂
              (T.shahidiIntertwining (Nat.add_one_pos m) (Nat.add_one_pos n) s π₁ π₂ hμ
                hπ₁ hπ₂ f)) z' ∧
          z' = c⁻¹ * z := by
  let := T.topology
  let := localCoefficientGammaTopologicalRing T
  let := T.leviTopologicalGroup (twoBlocks (m + 1) (n + 1) (Nat.add_one_pos m)
    (Nat.add_one_pos n))
  intro hπ₁ hπ₂ ℓ₁ ℓ₂ f c
  have hA : HasIntertwiningIntegral (m + 1) (n + 1)
      (pairRepresentation (Nat.add_one_pos m) (Nat.add_one_pos n) π₁ π₂) μ
      (T.shahidiSourceEval (Nat.add_one_pos m) (Nat.add_one_pos n) s π₁ π₂ f.val)
      (fun g => pairFlip.symm (T.shahidiTargetEval (Nat.add_one_pos m) (Nat.add_one_pos n) s
        π₁ π₂ (T.shahidiIntertwining (Nat.add_one_pos m) (Nat.add_one_pos n) s π₁ π₂ hμ
          hπ₁ hπ₂ f) g)) :=
    fun g => T.hasIntegral_shahidiIntertwining (Nat.add_one_pos m) (Nat.add_one_pos n) s hμ
      hπ₁ hπ₂ f g
  have hswap := swappedJacquetIntegrand_pairFlip_symm m n ψ ℓ₁ ℓ₂
    (T.shahidiTargetEval (Nat.add_one_pos m) (Nat.add_one_pos n) s π₁ π₂
      (T.shahidiIntertwining (Nat.add_one_pos m) (Nat.add_one_pos n) s π₁ π₂ hμ hπ₁ hπ₂ f))
  constructor
  · rintro ⟨hc, A, z, z', hA', hz, hz', rfl⟩
    obtain rfl := hA'.unique (T.leviCompactOpenCofinal _)
      (isSmooth_pairRepresentation _ _ hπ₁ hπ₂) hA
    refine ⟨hc, z, c⁻¹ * z, hz, ?_, rfl⟩
    unfold HasLeviSwappedJacquetIntegral at hz' ⊢
    rwa [hswap] at hz'
  · rintro ⟨hc, z, z', hz, hz', rfl⟩
    refine ⟨hc, _, z, c⁻¹ * z, hA, hz, ?_, rfl⟩
    unfold HasLeviSwappedJacquetIntegral at hz' ⊢
    rwa [hswap]

end Literal

end Langlands.PadicField.TopologicalData

namespace Langlands.Shahidi

open MeasureTheory HarmonicAnalysis Whittaker
open scoped NNReal

universe uF uV

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)

/-- The same measure rescaling for the coefficient quantified over nonzero
standard Whittaker functionals. -/
theorem leviShahidiLocalCoefficient_smul_measure {m n : ℕ}
    {V₁ V₂ : Type uV} [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
    (π₁ : Representation ℂ (GeneralLinear (m + 1) F.Carrier) V₁)
    (π₂ : Representation ℂ (GeneralLinear (n + 1) F.Carrier) V₂) :
    letI := F.canonicalTopologicalData.topology
    letI := borel F.Carrier
    ∀ {ψ : UnitaryAdditiveCharacter F.Carrier}
      {μ μJ : Measure (Matrix (Fin (n + 1)) (Fin (m + 1)) F.Carrier)}
      {μJ' : Measure (Matrix (Fin (m + 1)) (Fin (n + 1)) F.Carrier)}
      {C : RatFunc ℂ},
      F.canonicalTopologicalData.IsLeviShahidiLocalCoefficient π₁ π₂ ψ μ μJ μJ' C →
      ∀ {a b : ℝ≥0}, a ≠ 0 → b ≠ 0 →
      F.canonicalTopologicalData.IsLeviShahidiLocalCoefficient π₁ π₂ ψ
        (a • μ) (b • μJ) (b • μJ') ((a : ℂ)⁻¹ • C) := by
  let := F.canonicalTopologicalData.topology
  let := borel F.Carrier
  let := localCoefficientGammaTopologicalRing F.canonicalTopologicalData
  intro ψ μ μJ μJ' C h a b ha hb
  refine ⟨h.1, fun ℓ₁ hℓ₁ ℓ₂ hℓ₂ h₁ h₂ => ?_⟩
  exact IsLeviLocalCoefficient.smul_measure (h.2 ℓ₁ hℓ₁ ℓ₂ hℓ₂ h₁ h₂) ha hb

end Langlands.Shahidi
