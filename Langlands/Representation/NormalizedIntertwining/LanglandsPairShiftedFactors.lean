import Langlands.Representation.RankinSelberg.GroupedLFactorReduction
import Langlands.Representation.RankinSelberg.LanglandsFactors
import Langlands.Representation.RankinSelberg.LanglandsPairEpsilonFactorExistenceProof
import Langlands.Representation.RankinSelberg.LanglandsPairEpsilonUniverseComparisonProof
import Langlands.Representation.RankinSelberg.LanglandsPairLFactorExistenceProof
import Langlands.Representation.RankinSelberg.LanglandsTypeLFactorProof
import Langlands.Representation.RankinSelberg.UnramifiedTwistEpsilonProof
import Langlands.Representation.CuspidalSupport.CuspidalEmbeddingProof

/-! Evaluation of pair factors through chosen Langlands data. -/

noncomputable section

namespace Langlands.RankinSelberg

open GeneralLinear HarmonicAnalysis PadicField.TopologicalData Polynomial

universe uF uV uW

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)

local instance langlandsPairShiftedFactorsTopology : TopologicalSpace F.Carrier :=
  F.canonicalTopologicalData.topology

variable (ψ : UnitaryAdditiveCharacter F.Carrier)
  (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)

section Universe

variable {r t : ℕ}
  {π : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (r + 1) F.Carrier)}
  {σ : SmoothRep.{0, uF, max uF uW} ℂ (GeneralLinear (t + 1) F.Carrier)}

/-- Polynomial certificates across the two block universes have the same polynomial. -/
theorem IsLanglandsPairLPolynomial.eq_of_saturated {L L' : ℂ[X]}
    (hL : IsLanglandsPairLPolynomial.{uF, uV, uW} F ψ ν.val π σ L)
    (hL' : IsLanglandsPairLPolynomial.{uF, max uF uV, max uF uW} F ψ ν.val π σ L') :
    L = L' := by
  obtain ⟨⟨d, hd⟩, ⟨e, he⟩, hall⟩ := hL
  let a := d.universeLiftStandardModuleEquiv.{uF, uV, uF}
  let b := e.universeLiftStandardModuleEquiv.{uF, uW, uF}
  have hd' := (Classification.isIrreducibleQuotient_iff_of_equiv a).mp hd
  have he' := (Classification.isIrreducibleQuotient_iff_of_equiv b).mp he
  exact (hall d e hd he).unique ((IsPadicSymmetricLPolynomial.congr_equiv a b).mpr
    (hL'.2.2 _ _ hd' he'))

/-- The L-polynomial certificate extends to data in the field and carrier universes. -/
theorem IsLanglandsPairLPolynomial.saturated {L : ℂ[X]}
    (hL : IsLanglandsPairLPolynomial.{uF, uV, uW} F ψ ν.val π σ L) :
    IsLanglandsPairLPolynomial.{uF, max uF uV, max uF uW} F ψ ν.val π σ L := by
  obtain ⟨d, hd⟩ := hL.1
  obtain ⟨e, he⟩ := hL.2.1
  have hπ := (CuspidalSupport.cuspidalEmbedding F F.canonicalTopologicalData
    (r + 1) π hd.1).1
  have hσ := (CuspidalSupport.cuspidalEmbedding F F.canonicalTopologicalData
    (t + 1) σ he.1).1
  obtain ⟨L', hL'⟩ := langlandsPairLFactorExistence.{uF, max uF uV, max uF uW}
    p F ψ ν r t π σ hd.1 hπ he.1 hσ
  simpa only [hL.eq_of_saturated F ψ ν hL'] using hL'

/-- The epsilon certificate extends to data in the field and carrier universes. -/
theorem IsLanglandsPairEpsilonFactor.saturated {ε : ℂˣ × ℤ}
    (hε : IsLanglandsPairEpsilonFactor.{uF, uV, uW} F ψ ν.val π σ ε) :
    IsLanglandsPairEpsilonFactor.{uF, max uF uV, max uF uW} F ψ ν.val π σ ε := by
  obtain ⟨d, hd⟩ := hε.1
  obtain ⟨e, he⟩ := hε.2.1
  have hπ := (CuspidalSupport.cuspidalEmbedding F F.canonicalTopologicalData
    (r + 1) π hd.1).1
  have hσ := (CuspidalSupport.cuspidalEmbedding F F.canonicalTopologicalData
    (t + 1) σ he.1).1
  obtain ⟨ε', hε'⟩ := langlandsPairEpsilonFactorExistence.{uF, uV, uW}
    p F ψ ν r t π σ hd.1 hπ he.1 hσ
  have h := hε.unique (langlandsPairEpsilonUniverseComparison.{uF, uV, uW} p F ψ ν.val
    r t π σ ε' hε')
  simpa only [h] using hε'

end Universe

private theorem eval_realTwistPolynomial (P : ℂ[X]) (a : ℝ) (s : ℂ) :
    (realTwistPolynomial F a P).eval (spectralPoint F.canonicalTopologicalData.residueCardinality s) =
      P.eval (spectralPoint F.canonicalTopologicalData.residueCardinality (s + (a : ℂ))) := by
  simp only [realTwistPolynomial, coe_compRingHom_apply, eval_comp, eval_mul, eval_C, eval_X]
  rw [spectralPoint_add F.canonicalTopologicalData.residueCardinality_gt_one s (a : ℂ)]
  rfl

/-- Evaluate the L-polynomial of a Langlands pair by multiplying shifted
L-polynomials of the untwisted tempered blocks. -/
theorem IsLanglandsPairLPolynomial.eval_eq_prod_realTwists
    {r t : ℕ}
    {π : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (r + 1) F.Carrier)}
    {σ : SmoothRep.{0, uF, max uF uW} ℂ (GeneralLinear (t + 1) F.Carrier)}
    {L : ℂ[X]} (hL : IsLanglandsPairLPolynomial F ψ ν.val π σ L)
    (d : TemperedLanglandsDatum.{uV, uF} F.canonicalTopologicalData (r + 1))
    (e : TemperedLanglandsDatum.{uW, uF} F.canonicalTopologicalData (t + 1))
    (hd : d.IsLanglandsQuotient π) (he : e.IsLanglandsQuotient σ)
    (P : Fin d.shape.length → Fin e.shape.length → ℂ[X])
    (hP : ∀ i j, IsPadicRankLPolynomial F ψ ν.val (d.blocks i).representation
      (e.blocks j).representation (P i j)) (s : ℂ) :
    L.eval (spectralPoint F.canonicalTopologicalData.residueCardinality s) =
      ∏ i, ∏ j, (P i j).eval (spectralPoint F.canonicalTopologicalData.residueCardinality (s + (d.exponent i : ℂ) + (e.exponent j : ℂ))) := by
  obtain ⟨L', P', hL', hP', hprod⟩ := langlandsTypeLFactor p F ψ ν r t d e
  rw [(hL.2.2 d e hd he).unique hL', hprod, eval_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [eval_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  have ht := (hP i j).twist_real F ψ ν (d.exponent i) (e.exponent j)
  have h := (hP' i j).unique ht
  rw [h, eval_realTwistPolynomial, eval_realTwistPolynomial]
  congr 2
  ring

private theorem epsilonMonomial_shift_of_coeff {e e' : ℂˣ × ℤ} {a : ℂ}
    (hm : e'.2 = e.2) (hc : (e'.1 : ℂ) = (e.1 : ℂ) * (F.canonicalTopologicalData.residueCardinality : ℂ) ^ (-((e.2 : ℂ) * a)))
    (s : ℂ) :
    epsilonMonomial F.canonicalTopologicalData.residueCardinality e'.1 e'.2 s = epsilonMonomial F.canonicalTopologicalData.residueCardinality e.1 e.2 (s + a) := by
  have hpow : (F.canonicalTopologicalData.residueCardinality : ℂ) ^ (-((e.2 : ℂ) * a)) = spectralPoint F.canonicalTopologicalData.residueCardinality a ^ e.2 := by
    rw [neg_mul_eq_mul_neg, Complex.cpow_int_mul]
    rfl
  simp only [epsilonMonomial, hm, hc, hpow, spectralPoint_add F.canonicalTopologicalData.residueCardinality_gt_one, mul_zpow]
  ring

/-- Apply the epsilon-factor twist identity to both arguments at real
exponents, keeping the resulting translation of the spectral variable. -/
theorem IsPadicRankEpsilonFactor.exists_twist_real
    {r t : ℕ} {V : Type uV} {W : Type uW}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {π : Representation ℂ (GeneralLinear r F.Carrier) V}
    {σ : Representation ℂ (GeneralLinear t F.Carrier) W} {e : ℂˣ × ℤ}
    (he : IsPadicRankEpsilonFactor F ψ ν.val π σ e) (a b : ℝ) :
    ∃ e' : ℂˣ × ℤ, IsPadicRankEpsilonFactor F ψ ν.val
      (realPowerTwist (F.canonicalTopologicalData.determinantNorm r) a π)
      (realPowerTwist (F.canonicalTopologicalData.determinantNorm t) b σ) e' ∧
      ∀ s, epsilonMonomial F.canonicalTopologicalData.residueCardinality e'.1 e'.2 s =
        epsilonMonomial F.canonicalTopologicalData.residueCardinality e.1 e.2 (s + (a : ℂ) + (b : ℂ)) := by
  cases r with
  | zero => exact False.elim he
  | succ r =>
    cases t with
    | zero => exact False.elim he
    | succ t =>
      obtain ⟨e₁, hm₁, hc₁, he₁, _⟩ := unramifiedTwistEpsilon p F ψ ν r t π σ (b : ℂ)
        (realTwistCharacter F b).toMonoidHom (realTwistCharacter_spec F b) e he
      obtain ⟨e₂, hm₂, hc₂, _, he₂⟩ := unramifiedTwistEpsilon p F ψ ν r t π
        (realPowerTwist (F.canonicalTopologicalData.determinantNorm (t + 1)) b σ) (a : ℂ)
        (realTwistCharacter F a).toMonoidHom (realTwistCharacter_spec F a) e₁ he₁
      exact ⟨e₂, he₂, fun s => (epsilonMonomial_shift_of_coeff F hm₂ hc₂ s).trans
        (epsilonMonomial_shift_of_coeff F hm₁ hc₁ (s + (a : ℂ)))⟩

/-- The epsilon monomial of a Langlands pair evaluates as the product of
the monomials of any chosen square-integrable quotient data. -/
theorem IsLanglandsPairEpsilonFactor.monomial_eq_prod
    {r t : ℕ}
    {π : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (r + 1) F.Carrier)}
    {σ : SmoothRep.{0, uF, max uF uW} ℂ (GeneralLinear (t + 1) F.Carrier)}
    {ε : ℂˣ × ℤ} (hε : IsLanglandsPairEpsilonFactor F ψ ν.val π σ ε)
    (d : SquareIntegrableLanglandsDatum.{uV, uF} F.canonicalTopologicalData (r + 1))
    (e : SquareIntegrableLanglandsDatum.{uW, uF} F.canonicalTopologicalData (t + 1))
    (hd : d.IsLanglandsQuotient π) (he : e.IsLanglandsQuotient σ)
    (b : Fin d.shape.length → Fin e.shape.length → ℂˣ × ℤ)
    (hb : ∀ i j, IsPadicRankEpsilonFactor F ψ ν.val (d.blocks i).representation
      (e.blocks j).representation (b i j)) (s : ℂ) :
    epsilonMonomial F.canonicalTopologicalData.residueCardinality ε.1 ε.2 s = ∏ i, ∏ j, epsilonMonomial F.canonicalTopologicalData.residueCardinality (b i j).1 (b i j).2 s := by
  have h := (hε.2.2 d e hd he).unique (e' := epsilonFactorProduct b) ⟨b, hb, rfl⟩
  rw [h, epsilonMonomial_factorProduct _ F.canonicalTopologicalData.residueCardinality_gt_one]

end Langlands.RankinSelberg
