import Langlands.Representation.NormalizedIntertwining.TemperedNormalizingFactors
import Langlands.Correspondence.AutomorphicGammaGerm
import Langlands.Group.GL.InversionRoots
import Langlands.Group.GL.TwoBlockShape

/-! # A maximal two-block exchange

The normalizer is the Library's quotient of products for the transposition.
On the line `(z,0)` the inversion product has just the pair `(0,1)`. The
local coefficient formula in terms of the pair factors remains an input.
-/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining.TwoBlock

open Filter GeneralLinear NormalizedIntertwining RankinSelberg _root_.Polynomial
open HarmonicAnalysis Plancherel ProductLeviChamber
open scoped _root_.Topology

universe u v

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)

/-- The adjacent exchange of two blocks. -/
abbrev swap : Equiv.Perm (Fin 2) := Equiv.swap 0 1

/-- An unramified parameter line with first minus second exponent equal to `z`. -/
def line (z : ℂ) : Fin 2 → ℂ := ![z, 0]

@[simp] theorem line_zero : line 0 = 0 := by
  funext i
  fin_cases i <;> rfl

variable (L : Fin 2 → Fin 2 → ℂ[X]) (e : Fin 2 → Fin 2 → ℂˣ × ℤ) (Pd : ℂ[X])

/-- The rational normalizer on the line, used only as a punctured germ. -/
def normalizer (z : ℂ) : ℂ :=
  normalizingNumerator F.canonicalTopologicalData swap L (line z) /
    normalizingDenominator F.canonicalTopologicalData swap L e (line z)

/-- The Rankin–Selberg expression for the coefficient, with `Pd` the
reciprocal polynomial of the dual pair. -/
def gamma : ℂ → ℂ :=
  polynomialGammaExpression F.canonicalTopologicalData.residueCardinality
    (e 0 1).1 (e 0 1).2 (L 0 1) Pd

/-- Reciprocal of the L-value of a pair. -/
abbrev reciprocal (P : ℂ[X]) (z : ℂ) : ℂ :=
  P.eval (spectralPoint F.canonicalTopologicalData.residueCardinality z)

theorem normalizer_eq (z : ℂ) :
    normalizer F L e z = reciprocal F (L 0 1) (1 + z) /
      (reciprocal F (L 0 1) z * epsilonMonomial F.canonicalTopologicalData.residueCardinality
        (e 0 1).1 (e 0 1).2 z) := by
  have hi : permutationInversions 2 swap = {(0, 1)} :=
    permutationInversions_adjacentSwap (i := (0 : Fin 2)) (j := 1) rfl
  simp only [normalizer, normalizingNumerator, normalizingDenominator, hi, Finset.prod_singleton]
  change reciprocal F (L 0 1) (1 + z - 0) / (reciprocal F (L 0 1) (z - 0) *
    epsilonMonomial _ _ _ (z - 0)) = _
  rw [sub_zero, sub_zero]

/-- The unshifted polynomial and epsilon monomial cancel on a deleted
neighborhood, even when the polynomial vanishes at the central point. -/
theorem cancel (hL : L 0 1 ≠ 0) :
    gamma F L e Pd * normalizer F L e =ᶠ[𝓝[≠] 0]
      (fun z => reciprocal F (L 0 1) (1 + z) / reciprocal F Pd (1 - z)) := by
  let q := F.canonicalTopologicalData.residueCardinality
  have hq : 1 < q := F.canonicalTopologicalData.residueCardinality_gt_one
  have hpos : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  filter_upwards [polynomial_spectralPoint_eventually_ne_zero q hq (L 0 1) hL 0] with z hz
  have hε := epsilonMonomial_ne_zero q hpos (e 0 1).1 (e 0 1).2 z
  rw [Pi.mul_apply, normalizer_eq]
  change epsilonMonomial q (e 0 1).1 (e 0 1).2 z * (reciprocal F Pd (1 - z))⁻¹ /
    (reciprocal F (L 0 1) z)⁻¹ * (reciprocal F (L 0 1) (1 + z) /
    (reciprocal F (L 0 1) z * epsilonMonomial q (e 0 1).1 (e 0 1).2 z)) = _
  change reciprocal F (L 0 1) z ≠ 0 at hz
  rw [div_inv_eq_mul, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
  calc
    _ = (reciprocal F (L 0 1) z * (reciprocal F (L 0 1) z)⁻¹) *
        (epsilonMonomial q (e 0 1).1 (e 0 1).2 z *
          (epsilonMonomial q (e 0 1).1 (e 0 1).2 z)⁻¹) *
        (reciprocal F (L 0 1) (1 + z) * (reciprocal F Pd (1 - z))⁻¹) := by ring
    _ = _ := by rw [mul_inv_cancel₀ hz, mul_inv_cancel₀ hε, one_mul, one_mul]

/-- A holomorphic representative of the product germ, including its value
at the possible singular point. -/
theorem analytic_extension {C : ℂ → ℂ} (hC : C =ᶠ[𝓝[≠] 0] gamma F L e Pd)
    (hL : L 0 1 ≠ 0) (hd : reciprocal F Pd 1 ≠ 0) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ C * normalizer F L e =ᶠ[𝓝[≠] 0] g ∧
      g 0 = reciprocal F (L 0 1) 1 / reciprocal F Pd 1 := by
  refine ⟨fun z => reciprocal F (L 0 1) (1 + z) / reciprocal F Pd (1 - z), ?_,
    (hC.mul (EventuallyEq.refl _ _)).trans (cancel F L e Pd hL), by simp⟩
  have ha (P : ℂ[X]) (s : ℂ) : AnalyticAt ℂ (reciprocal F P) s :=
    analyticAt_polynomial_spectralPoint _ F.canonicalTopologicalData.residueCardinality_gt_one P s
  have hm : AnalyticAt ℂ (fun z : ℂ => 1 + z) 0 := analyticAt_const.add analyticAt_id
  have hs : AnalyticAt ℂ (fun z : ℂ => 1 - z) 0 := analyticAt_const.sub analyticAt_id
  exact ((ha _ _).comp hm).div ((ha _ _).comp hs) (by simpa using hd)

/-- The limiting ratio in AGIKMS Lemma 2.2.1. -/
theorem product_limit {C : ℂ → ℂ} (hC : C =ᶠ[𝓝[≠] 0] gamma F L e Pd)
    (hL : L 0 1 ≠ 0) (hd : reciprocal F Pd 1 ≠ 0) :
    Tendsto (C * normalizer F L e) (𝓝[≠] 0)
      (𝓝 (reciprocal F (L 0 1) 1 / reciprocal F Pd 1)) := by
  obtain ⟨g, hg, heq, hval⟩ := analytic_extension F L e Pd hC hL hd
  rw [← hval]
  exact (hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' heq.symm

local instance fieldTopology : TopologicalSpace F.Carrier := F.canonicalTopologicalData.topology

variable {N k : ℕ} {hk : 0 < k} {hkN : k < N}
    {ψ : UnitaryAdditiveCharacter F.Carrier}
    {ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ}
    {π : Blocks.{u, max u v} F.canonicalTopologicalData (twoBlock N k hk hkN)}

local instance length_ne_zero : NeZero (twoBlock N k hk hkN).length :=
  inferInstanceAs (NeZero 2)

/-- For tempered blocks, both reciprocal polynomials are nonzero at the
shifted argument. No regularity at the unshifted argument is required. -/
theorem shifted_ne_zero
    (hπ : ∀ i, (π i).representation.IsIrreducible ∧
      F.canonicalTopologicalData.IsTempered (π i).representation)
    (hL : IsInversionPairFactors.{u,v} F ψ ν swap π L e)
    (hd : IsBlockPairLPolynomial.{u,v} F ψ ν (contragredientBlock π 0) (π 1) Pd) :
    reciprocal F (L 0 1) 1 ≠ 0 ∧ reciprocal F Pd 1 ≠ 0 := by
  let T := F.canonicalTopologicalData
  have hq := T.residueCardinality_gt_one
  have hq0 : 0 < T.residueCardinality := by omega
  have hr : ‖spectralPoint T.residueCardinality 1‖ < 1 := by
    rw [spectralPoint, Complex.norm_natCast_cpow_of_pos hq0, Complex.neg_re, Complex.one_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg (Nat.one_lt_cast.mpr hq) (by norm_num)
  have hir (i : Fin 2) : (contragredientBlock π i).representation.IsIrreducible := by
    let _ := T.generalLinearTopologicalGroup ((twoBlock N k hk hkN).size i)
    exact (SmoothRep.isIrreducible_contragredient_iff
      (compactOpen_cofinal F T _) (π i) (hπ i).2.isAdmissible).2 (hπ i).1
  have ht (i : Fin 2) : T.IsTempered (contragredientBlock π i).representation := by
    let _ := T.generalLinearTopologicalGroup ((twoBlock N k hk hkN).size i)
    exact (hπ i).2.smoothContragredient
  have hi : permutationInversions 2 swap = {(0, 1)} :=
    permutationInversions_adjacentSwap (i := (0 : Fin 2)) (j := 1) rfl
  have hm : (0, 1) ∈ permutationInversions 2 swap := by simp [hi]
  exact ⟨TemperedStrict.isBlockPairLPolynomial_poleFree (hL (0, 1) hm).1
    (hπ 0).1 (hπ 0).2 (hir 1) (ht 1) hr,
    TemperedStrict.isBlockPairLPolynomial_poleFree hd (hir 0) (ht 0) (hπ 1).1 (hπ 1).2 hr⟩

/-- The maximal comparison for the pair polynomials of actual tempered
blocks, conditional on the identification of the coefficient germ. -/
theorem tempered_limit
    (hπ : ∀ i, (π i).representation.IsIrreducible ∧
      F.canonicalTopologicalData.IsTempered (π i).representation)
    (hL : IsInversionPairFactors.{u,v} F ψ ν swap π L e)
    (hd : IsBlockPairLPolynomial.{u,v} F ψ ν (contragredientBlock π 0) (π 1) Pd)
    {C : ℂ → ℂ} (hC : C =ᶠ[𝓝[≠] 0] gamma F L e Pd) :
    Tendsto (C * normalizer F L e) (𝓝[≠] 0)
      (𝓝 (reciprocal F (L 0 1) 1 / reciprocal F Pd 1)) := by
  obtain ⟨h, h'⟩ := shifted_ne_zero F L e Pd hπ hL hd
  refine product_limit F L e Pd hC ?_ h'
  intro h0
  exact h (by simp [reciprocal, h0])

end Langlands.Endoscopy.GenericIntertwining.TwoBlock
