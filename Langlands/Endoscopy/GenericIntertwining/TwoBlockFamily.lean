import Langlands.Endoscopy.GenericIntertwining.TwoBlock
import Langlands.Representation.NormalizedIntertwining.RegularEvalAnalytic

/-! # Two-block rational presentations along the parameter line -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining.TwoBlock

open Filter GeneralLinear NormalizedIntertwining RankinSelberg ProductLeviChamber
open HarmonicAnalysis _root_.Polynomial
open scoped _root_.Topology

universe u v

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p}
local instance : TopologicalSpace F.Carrier := F.canonicalTopologicalData.topology

variable {N k : ℕ} {hk : 0 < k} {hkN : k < N}

/-- Rational families from the given block induction to the exchanged one. -/
abbrev Family (π : Blocks.{u, max u v} F.canonicalTopologicalData (twoBlock N k hk hkN)) :=
  RationalFamily π (permutedBlocks swap π) id (permutedParameter swap)

/-- Witnesses of the normalized presentation, keeping the very same
pair factors and unnormalized presentation available for the comparison. -/
structure Presentation (ψ : UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    (π : Blocks.{u, max u v} F.canonicalTopologicalData (twoBlock N k hk hkN))
    (L : Fin 2 → Fin 2 → ℂ[X]) (e : Fin 2 → Fin 2 → ℂˣ × ℤ)
    (J R : Family π) : Prop where
  factors : IsInversionPairFactors.{u,v} F ψ ν swap π L e
  integral : IsSelfDualUnnormalizedPresentation.{u,v} F ψ ν swap π J
  cleared : ∀ s : Fin 2 → ℂ,
    (normalizingNumerator F.canonicalTopologicalData swap L s * J.denAt s) • R.num s =
      (R.denAt s * normalizingDenominator F.canonicalTopologicalData swap L e s) • J.num s
  regular : R.IsRegularAt (line 0)

variable {ψ : UnitaryAdditiveCharacter F.Carrier}
    {ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ}
    {π : Blocks.{u, max u v} F.canonicalTopologicalData (twoBlock N k hk hkN)}
    {L : Fin 2 → Fin 2 → ℂ[X]} {e : Fin 2 → Fin 2 → ℂˣ × ℤ} {J R : Family π}

theorem Presentation.normalized (h : Presentation.{u,v} ψ ν π L e J R) :
    IsNormalizedPresentation.{u,v} F ψ ν swap π R :=
  ⟨L, e, J, h.factors, h.integral, h.cleared⟩

/-- Evaluation of a regular normalized presentation on the block model. -/
theorem normalized_value {B : BlockShape N}
    {ρ : Blocks.{u, max u v} F.canonicalTopologicalData B}
    {σ : Equiv.Perm (Fin B.length)}
    {P : RationalFamily ρ (permutedBlocks σ ρ) id (permutedParameter σ)}
    {s : Fin B.length → ℂ}
    (h : IsNormalizedPresentation.{u,v} F ψ ν σ ρ P) (hr : P.IsRegularAt s) :
    IsNormalizedValue.{u,v} F ψ ν σ ρ s (P.value s) :=
  ⟨P, h, hr, rfl⟩

private theorem regular_germ (P : Family π) (hP : ∃ z, P.IsRegularAt (line z)) :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), P.IsRegularAt (line z) := by
  have hl : Differentiable ℂ line := by
    apply differentiable_pi.mpr
    intro i
    fin_cases i
    · exact differentiable_id
    · exact differentiable_const _
  have ha : AnalyticOnNhd ℂ P.denAt Set.univ := analyticOnNhd_regularEval _ _
  let D : LocalFactor.ReciprocalEntire := {
    denominator := fun z => P.denAt (line z)
    entire := fun z => (ha _ (Set.mem_univ _)).differentiableAt.comp z (hl z)
    nonzero := hP }
  exact D.denominator_eventually_ne_zero 0

private theorem clear_value {V : Type*} [AddCommGroup V] [Module ℂ V] {a b c d : ℂ}
    {x y : V} (h : (a * c) • y = (d * b) • x) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
    c⁻¹ • x = (a / b) • (d⁻¹ • y) := by
  calc
    _ = (c⁻¹ * (d * b)⁻¹) • ((d * b) • x) := by
      rw [smul_smul, mul_assoc, inv_mul_cancel₀ (mul_ne_zero hd hb), mul_one]
    _ = _ := by
      rw [← h, smul_smul, smul_smul]
      congr 1
      field_simp

/-- The proportionality on a punctured neighborhood follows from the
cleared rational identity, even when the unnormalized family has a pole. -/
theorem Presentation.normalization (h : Presentation.{u,v} ψ ν π L e J R) (hL : L 0 1 ≠ 0) :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), J.value (line z) = normalizer F L e z • R.value (line z) := by
  obtain ⟨c, hc⟩ := h.integral
  have hi : permutationInversions 2 swap = {(0, 1)} :=
    permutationInversions_adjacentSwap (i := (0 : Fin 2)) (j := 1) rfl
  have he : ∃ z, J.IsRegularAt (line z) := by
    refine ⟨(c : ℂ) + 1, (hc _ ?_).1⟩
    change ∀ ij ∈ permutationInversions 2 swap, _
    rw [hi]
    intro ij hij
    rw [Finset.mem_singleton] at hij
    subst ij
    change c < ((c : ℂ) + 1 - 0).re
    simp
  have hq := F.canonicalTopologicalData.residueCardinality_gt_one
  have hpos : (0 : ℝ) < F.canonicalTopologicalData.residueCardinality := by
    exact_mod_cast (show 0 < F.canonicalTopologicalData.residueCardinality by omega)
  filter_upwards [regular_germ J he, regular_germ R ⟨0, h.regular⟩,
    polynomial_spectralPoint_eventually_ne_zero _ hq (L 0 1) hL 0] with z hj hr hz
  refine clear_value (h.cleared (line z)) ?_ hj hr
  simp only [normalizingDenominator, hi, Finset.prod_singleton]
  change (L 0 1).eval (spectralPoint _ (z - 0)) * epsilonMonomial _ _ _ (z - 0) ≠ 0
  rw [sub_zero]
  exact mul_ne_zero hz (epsilonMonomial_ne_zero _ hpos _ _ _)

end Langlands.Endoscopy.GenericIntertwining.TwoBlock
