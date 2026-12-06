import Langlands.Representation.NormalizedIntertwining.Normalized
import Langlands.Representation.Classification.TemperedSmoothDualityProof
import Langlands.Representation.RankinSelberg.AnalyticTemperedLFactor
import Langlands.Representation.RankinSelberg.SquareIntegrableDataPoleOrder

/-!
# The normalizing factors in the strict tempered range

MW's normalizing factor `r(σ, π, ·)` has numerator `normalizingNumerator` and denominator
`normalizingDenominator`. Both are regular functions of the parameter character (Laurent
polynomials in the `q^{-s_i}`), and for irreducible tempered blocks neither vanishes when
`Re(s_i - s_j) > 0` on the inversions of `σ`: the Rankin–Selberg L-factor `L(x, π × π')` of two
tempered blocks has no pole in `Re(x) > 0`, so its reciprocal polynomial has no zero in `|z| < 1`
(Jacquet–Piatetski-Shapiro–Shalika, Proposition (8.4)). See the paired Markdown.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining.TemperedStrict

open GeneralLinear HarmonicAnalysis Plancherel Plancherel.UnramifiedOperatorFamily Polynomial
open RankinSelberg

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} {T : F.TopologicalData}

/-! ### Pole-freeness for tempered blocks -/

section Tempered

variable {ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier}
  {ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ}

/-- An irreducible tempered representation of `GL_n(F)`, `n > 0`, is equivalent to the standard
module of a one-block tempered Langlands datum with exponent `0`. -/
theorem tempered_single_datum {n : ℕ} (hn : 0 < n)
    (π : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n F.Carrier))
    (hi : letI := F.canonicalTopologicalData.topology; π.representation.IsIrreducible)
    (ht : letI := F.canonicalTopologicalData.topology
      F.canonicalTopologicalData.IsTempered π.representation) :
    ∃ d : F.canonicalTopologicalData.TemperedLanglandsDatum.{uV, uF} n,
      letI := F.canonicalTopologicalData.topology
      Nonempty (d.standardModule.representation.Equiv π.representation) := by
  let T := F.canonicalTopologicalData
  let _ := T.topology
  let _ := T.generalLinearTopologicalGroup n
  obtain ⟨A, _, ⟨e⟩⟩ := padicIrreducibleSmoothSmallRealization.{uF, max uF uV, uV}
    p F T n π hi
  let B := CuspidalSupport.LeviAdmissibility.oneBlock n hn
  let d : T.TemperedLanglandsDatum.{uV, uF} n :=
    { shape := B
      blocks := fun _ => A
      irreducible := fun _ => (isIrreducible_iff_of_equiv e).mp hi
      tempered := fun _ => (T.isTempered_iff_of_equiv e).mp ht
      exponent := fun _ => 0
      strictAnti := fun i j hij => (hij.ne (Subsingleton.elim (α := Fin 1) i j)).elim }
  let i : Fin B.length := ⟨0, Nat.one_pos⟩
  let τ (j : Fin B.length) := (T.twistedBlocks B d.blocks d.exponent j).representation
  let E := T.singleBlockNormalizedProductEquiv B rfl τ
    (fun j => (T.twistedBlocks B d.blocks d.exponent j).isSmooth) i
  have hτ : τ i = A.representation :=
    realPowerTwist_zero (T.determinantNorm n) A.representation
  let eτ := equivOfRepresentationEq hτ
  let eτ' := Representation.Equiv.mk eτ.toLinearEquiv (fun _ => eτ.isIntertwining' _)
  let eA := (eτ'.trans (T.castRankEquiv rfl A)).trans e.symm
  exact ⟨d, ⟨E.trans eA⟩⟩

/-- The block pair L-polynomial of two irreducible tempered representations has no zero in the
open unit disc. -/
theorem isBlockPairLPolynomial_poleFree {n t : ℕ}
    {π : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n F.Carrier)}
    {π' : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear t F.Carrier)}
    {P : ℂ[X]} (hP : IsBlockPairLPolynomial.{uF, uV} F ψ ν π π' P)
    (hi : letI := F.canonicalTopologicalData.topology; π.representation.IsIrreducible)
    (ht : letI := F.canonicalTopologicalData.topology
      F.canonicalTopologicalData.IsTempered π.representation)
    (hi' : letI := F.canonicalTopologicalData.topology; π'.representation.IsIrreducible)
    (ht' : letI := F.canonicalTopologicalData.topology
      F.canonicalTopologicalData.IsTempered π'.representation)
    {z : ℂ} (hz : ‖z‖ < 1) : P.eval z ≠ 0 := by
  cases n with
  | zero => exact False.elim hP
  | succ n =>
    cases t with
    | zero => exact False.elim hP
    | succ t =>
      let _ := F.canonicalTopologicalData.topology
      obtain ⟨d, ⟨e⟩⟩ := tempered_single_datum (Nat.succ_pos n) π hi ht
      obtain ⟨d', ⟨e'⟩⟩ := tempered_single_datum (Nat.succ_pos t) π' hi' ht'
      have h := hP.2.2 d d' ⟨hi, e.toIntertwiningMap, e.surjective⟩
        ⟨hi', e'.toIntertwiningMap, e'.surjective⟩
      let A := analyticTemperedLPolynomialData F ψ ν π.representation π'.representation hi ht hi' ht'
      have heq := ((IsPadicSymmetricLPolynomial.congr_equiv e e').mp h).unique A.spec
      rw [heq]
      exact A.poleFree z hz

set_option maxHeartbeats 1500000 in
/-- The numerator and denominator of the normalizing scalar are nonzero if
the blocks are tempered and the real parameter gaps on inversions are positive. -/
theorem normalizingFactors_ne_zero_of_tempered {N : ℕ} {B : BlockShape N}
    {π : Blocks.{uF, max uF uV} F.canonicalTopologicalData B}
    {σ : Equiv.Perm (Fin B.length)} {L : Fin B.length → Fin B.length → ℂ[X]}
    {e : Fin B.length → Fin B.length → ℂˣ × ℤ}
    (hL : IsInversionPairFactors.{uF, uV} F ψ ν σ π L e)
    (hπ : ∀ i, letI := F.canonicalTopologicalData.topology
      (π i).representation.IsIrreducible ∧ F.canonicalTopologicalData.IsTempered (π i).representation)
    {s : Fin B.length → ℂ}
    (hs : ∀ ij ∈ permutationInversions B.length σ, 0 < (s ij.1 - s ij.2).re) :
    normalizingNumerator F.canonicalTopologicalData σ L s ≠ 0 ∧
      normalizingDenominator F.canonicalTopologicalData σ L e s ≠ 0 := by
  let T := F.canonicalTopologicalData
  let _ := T.topology
  have hq := T.residueCardinality_gt_one
  have hq0 : 0 < T.residueCardinality := by omega
  have hp (ij : Fin B.length × Fin B.length) (hij : ij ∈ permutationInversions B.length σ)
      (x : ℂ) (hx : 0 < x.re) :
      (L ij.1 ij.2).eval (spectralPoint T.residueCardinality x) ≠ 0 := by
    let _ := T.generalLinearTopologicalGroup (B.size ij.2)
    have hd := (SmoothRep.isIrreducible_contragredient_iff
      (compactOpen_cofinal F T (B.size ij.2)) (π ij.2) (hπ ij.2).2.isAdmissible).2 (hπ ij.2).1
    have htd := (hπ ij.2).2.smoothContragredient
    apply isBlockPairLPolynomial_poleFree (hL ij hij).1 (hπ ij.1).1 (hπ ij.1).2 hd htd
    rw [spectralPoint, Complex.norm_natCast_cpow_of_pos hq0, Complex.neg_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg (Nat.one_lt_cast.mpr hq) (neg_neg_of_pos hx)
  constructor
  · apply Finset.prod_ne_zero_iff.mpr
    intro ij hij
    apply hp ij hij
    rw [Complex.sub_re, Complex.add_re, Complex.one_re]
    have h := hs ij hij
    rw [Complex.sub_re] at h
    linarith
  · apply Finset.prod_ne_zero_iff.mpr
    intro ij hij
    exact mul_ne_zero (hp ij hij _ (hs ij hij))
      (epsilonMonomial_ne_zero _ (Nat.cast_pos.mpr hq0) _ _ _)

end Tempered

end Langlands.NormalizedIntertwining.TemperedStrict
