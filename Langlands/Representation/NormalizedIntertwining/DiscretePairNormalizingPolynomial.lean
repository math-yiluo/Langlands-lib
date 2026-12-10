import Langlands.Representation.NormalizedIntertwining.NormalizedComposition
import Langlands.Representation.NormalizedIntertwining.TemperedNormalizingFactors
import Langlands.Representation.RankinSelberg.CenteredSegmentFamilyLProduct
import Langlands.Representation.RankinSelberg.HighlyRamified.ShellExpansion
import Langlands.Representation.RankinSelberg.SegmentHeadFactorProof
import Langlands.Representation.RankinSelberg.SupercuspidalEqualRankLFactorProof
import Langlands.Representation.RankinSelberg.UnitarySupportPairGammaOrder
import Langlands.Representation.Unramified.UnitaryPrincipalSeriesBlocks

/-! # Simple roots of the Rankin–Selberg polynomial for two discrete blocks -/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear HarmonicAnalysis Polynomial RankinSelberg Classification LocalFactor
open PadicField.TopologicalData

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}

local instance normalizingPolynomialTopology : TopologicalSpace F.Carrier :=
  F.canonicalTopologicalData.topology

local instance normalizingPolynomialGLTopology (n : ℕ) :
    IsTopologicalGroup (GeneralLinear n F.Carrier) :=
  F.canonicalTopologicalData.generalLinearTopologicalGroup n

private theorem isPadicRankLPolynomial_of_tempered
    {ψ : UnitaryAdditiveCharacter F.Carrier}
    {ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ}
    {n m : ℕ} {π : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n F.Carrier)}
    {σ : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear m F.Carrier)}
    {L : ℂ[X]} (hL : IsBlockPairLPolynomial.{uF, uV} F ψ ν π σ L)
    (hπ : π.IsIrreducible) (htπ : F.canonicalTopologicalData.IsTempered π.representation)
    (hσ : σ.IsIrreducible) (htσ : F.canonicalTopologicalData.IsTempered σ.representation) :
    IsPadicRankLPolynomial F ψ ν.val π.representation σ.representation L := by
  cases n with
  | zero => exact False.elim hL
  | succ n =>
    cases m with
    | zero => exact False.elim hL
    | succ m =>
      obtain ⟨d, ⟨e⟩⟩ := TemperedStrict.tempered_single_datum (Nat.succ_pos n) π hπ htπ
      obtain ⟨d', ⟨e'⟩⟩ := TemperedStrict.tempered_single_datum (Nat.succ_pos m) σ hσ htσ
      exact (IsPadicSymmetricLPolynomial.congr_equiv e e').mp
        (hL.2.2 d d' ⟨hπ, e.toIntertwiningMap, e.surjective⟩
          ⟨hσ, e'.toIntertwiningMap, e'.surjective⟩)

private theorem rootMultiplicity_product_linear_le_one {ι : Type*} [Fintype ι]
    (a : ι → ℂ) (ha : Function.Injective a) (x : ℂ) :
    (∏ i, (1 - C (a i) * X)).rootMultiplicity x ≤ 1 := by
  classical
  have hne (i : ι) : 1 - C (a i) * X ≠ 0 := by
    apply ne_zero_of_coeff_zero_eq_one
    simp
  have hmult (i : ι) : (1 - C (a i) * X).rootMultiplicity x =
      if a i * x = 1 then 1 else 0 := by
    by_cases h : a i * x = 1
    · have hfac : 1 - C (a i) * X = C (-a i) * (X - C x) := by
        rw [mul_sub, ← C_mul, neg_mul, h, C_neg]
        simp [sub_eq_add_neg, add_comm]
      rw [ite_eq_left h, hfac, rootMultiplicity_mul (hfac ▸ hne i),
        rootMultiplicity_C, rootMultiplicity_X_sub_C_self, zero_add]
    · rw [ite_eq_right h]
      apply rootMultiplicity_eq_zero
      simp only [IsRoot, eval_sub, eval_one, eval_mul, eval_C, eval_X, sub_eq_zero]
      exact fun he => h he.symm
  rw [rootMultiplicity_finsetProd _ _ (fun i _ => hne i)]
  simp_rw [hmult]
  rw [sum_ite_eq_ite_exists (fun i => a i * x = 1)]
  · split <;> omega
  · intro i j hi hj
    exact ha (mul_right_cancel₀ (right_ne_zero_of_mul_eq_one hi) (hi.trans hj.symm))

/-- The block pair polynomial of two square-integrable segment heads, with the second
block replaced by its smooth contragredient, has root multiplicity at most one. -/
theorem discreteBlockPairLPolynomial_rootMultiplicity_le_one
    (ψ : UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    {k : ℕ} {B : BlockShape k} (π : Blocks.{uF, max uF uV} F.canonicalTopologicalData B)
    (d : ∀ i, SquareIntegrableSegmentParameter.{uF, uV} F F.canonicalTopologicalData
      (B.size i) (π i))
    (hπ : ∀ i, (π i).IsIrreducible ∧ F.canonicalTopologicalData.IsSquareIntegrable
      (π i).representation)
    (i j : Fin B.length) {L : ℂ[X]}
    (hL : IsBlockPairLPolynomial.{uF, uV} F ψ ν (π i) (contragredientBlock π j) L)
    (x : ℂ) : L.rootMultiplicity x ≤ 1 := by
  classical
  let T := F.canonicalTopologicalData
  let q := T.residueCardinality
  have hq : 1 < q := T.residueCardinality_gt_one
  have hq₀ : 0 < q := lt_trans Nat.zero_lt_one hq
  have htem (l : Fin B.length) : T.IsTempered (π l).representation :=
    Unramified.isTempered_of_isSquareIntegrable F T (hπ l).2
  have hdual : (contragredientBlock π j).IsIrreducible :=
    (SmoothRep.isIrreducible_contragredient_iff (compactOpen_cofinal F T (B.size j))
      (π j) (htem j).isAdmissible).2 (hπ j).1
  have hL' := isPadicRankLPolynomial_of_tempered hL (hπ i).1 (htem i) hdual
    (htem j).smoothContragredient
  let E := (centeredSegmentBaseEulerFamily supercuspidalEqualRankLFactor ψ ν d i j).data
  let I := Fin (min (d i).segment.length (d j).segment.length)
  let shift (k : I) : ℝ := ((d i).segment.length + (d j).segment.length - 2) / 2 - (k : ℕ)
  have heval (z : ℂ) : L.eval (spectralPoint q z) =
      ∏ k : I, E.polynomial.eval (spectralPoint q (z + (shift k : ℂ))) := by
    have h := reciprocalProduct_of_squareIntegrableSegmentParameters F ψ ν segmentHeadLFactor
      (π i) (contragredientBlock π j) (d i) ((d j).contragredient F T)
      (centeredSegmentBaseEulerFamily_certified F ψ ν d supercuspidalEqualRankLFactor i j)
      0 0 (by simpa only [realPowerTwist_zero] using hL') z
    simp only [SquareIntegrableSegmentParameter.contragredient_segment, Segment.dual_length,
      add_zero] at h
    apply inv_injective
    simpa only [Finset.prod_inv_distrib, E, I, shift, q, T] using! h
  let a (v : I × ↥E.parameters) : ℂ := (v.2 : ℂ) * spectralPoint q (shift v.1 : ℂ)
  have ha : Function.Injective a := by
    intro v w h
    have hn (u : I × ↥E.parameters) : ‖a u‖ = (q : ℝ) ^ (-shift u.1) := by
      dsimp only [a]
      rw [norm_mul, E.norm_eq_one _ u.2.property, one_mul, spectralPoint,
        Complex.norm_natCast_cpow_of_pos hq₀, Complex.neg_re, Complex.ofReal_re]
    have he := congrArg norm h
    rw [hn v, hn w] at he
    have hshift :=
      (Real.strictMono_rpow_of_base_gt_one (show (1 : ℝ) < q by exact_mod_cast hq)).injective he
    have hidx : v.1 = w.1 := by
      apply Fin.ext
      dsimp [shift] at hshift
      exact_mod_cast (show ((v.1 : ℕ) : ℝ) = ((w.1 : ℕ) : ℝ) by linarith)
    refine Prod.ext hidx (Subtype.ext ?_)
    dsimp [a] at h
    rw [hidx] at h
    exact mul_right_cancel₀ (spectralPoint_ne_zero hq _) h
  have hP : L = ∏ v : I × ↥E.parameters, (1 - C (a v) * X) := by
    apply Polynomial.funext
    intro y
    by_cases hy : y = 0
    · subst y
      rw [← coeff_zero_eq_eval_zero, isBlockPairLPolynomial_coeff_zero hL]
      simp [eval_prod]
    · obtain ⟨z, rfl, -⟩ := HighlyRamified.exists_spectralPoint_eq hq hy
      rw [heval, eval_prod, Fintype.prod_prod_type]
      apply Finset.prod_congr rfl
      intro l _
      rw [LocalFactor.FiniteUnitaryEuler.polynomial, eval_prod, ← Finset.prod_coe_sort]
      apply Finset.prod_congr rfl
      intro b _
      simp only [eval_sub, eval_one, eval_mul, eval_C, eval_X, a,
        RankinSelberg.spectralPoint_add hq, mul_assoc]
  rw [hP]
  exact rootMultiplicity_product_linear_le_one a ha x

end Langlands.NormalizedIntertwining
