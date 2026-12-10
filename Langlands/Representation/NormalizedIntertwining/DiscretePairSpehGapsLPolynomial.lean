import Langlands.Representation.NormalizedIntertwining.DiscretePairNormalizingPolynomial
import Langlands.Representation.NormalizedIntertwining.DiscretePairLinkage

/-!
# L-polynomial values at the off-pole Speh gaps

The centered segment product places the real parts of its zeros in the
interval from the negative sum of the half-lengths to the negative absolute
difference of the half-lengths. A matching imaginary twist gives a zero at
the latter endpoint.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear HarmonicAnalysis Polynomial RankinSelberg Classification LocalFactor
  PadicField.TopologicalData

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}

local instance spehGapsLFieldTopology : TopologicalSpace F.Carrier :=
  F.canonicalTopologicalData.topology
local instance spehGapsLGLTopology (n : ℕ) : IsTopologicalGroup (GeneralLinear n F.Carrier) :=
  F.canonicalTopologicalData.generalLinearTopologicalGroup n

variable (ψ : UnitaryAdditiveCharacter F.Carrier)
  (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)

private theorem pairLPolynomial_of_cuspidal_match {r r' : ℕ} (h : r' = r) (hr : 0 < r)
    (A : SupercuspidalRep.{uF, max uF uV} (F := F.Carrier) (n := r))
    (A' : SupercuspidalRep.{uF, max uF uV} (F := F.Carrier) (n := r'))
    (w : ℂ)
    (e : Nonempty (SmoothRep.twist (F.canonicalTopologicalData.determinantComplexPower r w)
      (F.canonicalTopologicalData.isOpen_ker_determinantComplexPower r w) A.obj ≅ h ▸ A'.obj))
    {E : ℂ[X]} (hE : IsPadicRankLPolynomial F ψ ν.val A.obj.representation
      (smoothContragredient A'.obj.representation) E) :
    E.eval (spectralPoint F.canonicalTopologicalData.residueCardinality w) = 0 := by
  subst r'
  obtain ⟨r, rfl⟩ : ∃ n, r = n + 1 := ⟨r - 1, by omega⟩
  let D := CuspidalProductContragredient.dualRep F.canonicalTopologicalData A'
  obtain ⟨S, hS, hP⟩ := supercuspidalEqualRankLFactor p F ψ ν r
    A.obj.representation D.obj.representation A.property.1 A.property.2 D.property.1
    (isOfWhittakerType_of_supercuspidalKirillov (ψ := ψ)
      supercuspidalKirillov D.property.2 D.property.1)
  have hE' : IsPadicRankLPolynomial F ψ ν.val A.obj.representation D.obj.representation E := hE
  rw [hE'.unique ((isPadicSymmetricLPolynomial_of_le (Nat.le_refl r)).mpr hP), eval_prod]
  have ha : spectralPoint F.canonicalTopologicalData.residueCardinality (-w) ∈ S := by
    refine (hS _).mpr ⟨-w, rfl, Shahidi.complexPower F.canonicalTopologicalData.normalizedAbsUnits w, ?_, ?_⟩
    · intro x
      rw [neg_neg, Shahidi.complexPower_apply, normalizedAbsUnits_coe]
    · obtain ⟨e⟩ := e
      have hχ : (Shahidi.complexPower F.canonicalTopologicalData.normalizedAbsUnits w).comp
          (determinant : GeneralLinear (r + 1) F.Carrier →* F.Carrierˣ) =
            F.canonicalTopologicalData.determinantComplexPower (r + 1) w := by
        ext g
        rw [MonoidHom.comp_apply, Shahidi.complexPower_apply, F.canonicalTopologicalData.determinantComplexPower_apply]
        rfl
      rw [hχ]
      exact ⟨(SmoothRep.equivOfIso e).trans
        (SmoothRep.equivOfIso (A'.obj.bidualIso (compactOpen_cofinal F F.canonicalTopologicalData _) A'.property.2.1))⟩
  apply Finset.prod_eq_zero ha
  rw [eval_sub, eval_one, eval_mul, eval_C, eval_X,
    ← RankinSelberg.spectralPoint_add F.canonicalTopologicalData.residueCardinality_gt_one]
  simp [spectralPoint]

private theorem isPadicRankLPolynomial_of_blockPair
    {n n' : ℕ} {A : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n F.Carrier)}
    {A' : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n' F.Carrier)}
    {P : ℂ[X]} (hP : IsBlockPairLPolynomial.{uF, uV} F ψ ν A A' P)
    (hi : A.IsIrreducible) (ht : F.canonicalTopologicalData.IsTempered A.representation)
    (hi' : A'.IsIrreducible) (ht' : F.canonicalTopologicalData.IsTempered A'.representation) :
    IsPadicRankLPolynomial F ψ ν.val A.representation A'.representation P := by
  cases n with
  | zero => exact False.elim hP
  | succ n =>
    cases n' with
    | zero => exact False.elim hP
    | succ n' =>
      obtain ⟨e, ⟨h⟩⟩ := TemperedStrict.tempered_single_datum (Nat.succ_pos n) A hi ht
      obtain ⟨e', ⟨h'⟩⟩ := TemperedStrict.tempered_single_datum (Nat.succ_pos n') A' hi' ht'
      exact (IsPadicSymmetricLPolynomial.congr_equiv h h').mp
        (hP.2.2 e e' ⟨hi, h.toIntertwiningMap, h.surjective⟩
          ⟨hi', h'.toIntertwiningMap, h'.surjective⟩)

variable {N : ℕ} {B : BlockShape N} (π : Blocks.{uF, max uF uV} F.canonicalTopologicalData B)
  (d : ∀ i, SquareIntegrableSegmentParameter.{uF, uV} F F.canonicalTopologicalData (B.size i) (π i))
  (hπ : ∀ i, (π i).IsIrreducible ∧ F.canonicalTopologicalData.IsSquareIntegrable (π i).representation)
  (i j : Fin B.length) {L : ℂ[X]}
  (hL : IsBlockPairLPolynomial.{uF, uV} F ψ ν (π i) (contragredientBlock π j) L)

local notation "D₀" => SquareIntegrableSegmentParameter.segment (d i)
local notation "D₁" => SquareIntegrableSegmentParameter.segment (d j)
local notation "t₀" => (((Segment.length D₀ : ℝ) - 1) / 2)
local notation "t₁" => (((Segment.length D₁ : ℝ) - 1) / 2)
local notation "m" => min (Segment.length D₀) (Segment.length D₁)
local notation "E₀" => (centeredSegmentBaseEulerFamily supercuspidalEqualRankLFactor ψ ν d i j)

include hπ hL in
private theorem discretePairLPolynomial_eval (z : ℂ) :
    L.eval (spectralPoint F.canonicalTopologicalData.residueCardinality z) =
      ∏ k : Fin m, (E₀).data.polynomial.eval (spectralPoint F.canonicalTopologicalData.residueCardinality (z + ((t₀ + t₁ - k.val : ℝ) : ℂ))) := by
  have htem (l : Fin B.length) : F.canonicalTopologicalData.IsTempered (π l).representation :=
    Unramified.isTempered_of_isSquareIntegrable F F.canonicalTopologicalData (hπ l).2
  have hdual : (contragredientBlock π j).IsIrreducible :=
    (SmoothRep.isIrreducible_contragredient_iff (compactOpen_cofinal F F.canonicalTopologicalData (B.size j))
      (π j) (htem j).isAdmissible).2 (hπ j).1
  have hL' := isPadicRankLPolynomial_of_blockPair ψ ν hL (hπ i).1 (htem i) hdual
    (htem j).smoothContragredient
  have h := reciprocalProduct_of_squareIntegrableSegmentParameters F ψ ν segmentHeadLFactor
    (π i) (contragredientBlock π j) (d i) ((d j).contragredient F F.canonicalTopologicalData)
    (centeredSegmentBaseEulerFamily_certified F ψ ν d supercuspidalEqualRankLFactor i j)
    0 0 (by simpa only [realPowerTwist_zero] using hL') z
  simp only [SquareIntegrableSegmentParameter.contragredient_segment, Segment.dual_length,
    add_zero] at h
  apply inv_injective
  rw [h, Finset.prod_inv_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro k _
  congr 2
  push_cast
  ring

private theorem lastShift (l l' : ℕ) (hl : 0 < l) (hl' : 0 < l') :
    ((l : ℝ) - 1) / 2 + ((l' : ℝ) - 1) / 2 - ((min l l' - 1 : ℕ) : ℝ) =
      |((l : ℝ) - 1) / 2 - ((l' : ℝ) - 1) / 2| := by
  have hm : 1 ≤ min l l' := by omega
  rw [Nat.cast_sub hm, Nat.cast_one, Nat.cast_min]
  obtain h | h := le_total (l : ℝ) l'
  · rw [min_eq_left h, abs_of_nonpos (by linarith)]
    ring
  · rw [min_eq_right h, abs_of_nonneg (by linarith)]
    ring

include hπ hL in
/-- The square-integrable pair L-polynomial is nonzero outside its real-part zero interval. -/
theorem discretePairLPolynomial_eval_ne_zero_outside (z : ℂ)
    (hz : z.re < -(t₀ + t₁) ∨ -|t₀ - t₁| < z.re) :
    L.eval (spectralPoint F.canonicalTopologicalData.residueCardinality z) ≠ 0 := by
  rw [discretePairLPolynomial_eval ψ ν π d hπ i j hL]
  apply Finset.prod_ne_zero_iff.mpr
  intro k _
  have hmin := lastShift (D₀).length (D₁).length (D₀).length_pos (D₁).length_pos
  have hk : (k.val : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show k.val ≤ m - 1 by omega)
  have hnonneg : (0 : ℝ) ≤ k.val := Nat.cast_nonneg _
  have hre : (z + ((t₀ + t₁ - k.val : ℝ) : ℂ)).re ≠ 0 := by
    rw [Complex.add_re, Complex.ofReal_re]
    rcases hz with h | h <;> linarith
  have he := (E₀).data.denominator_ne_zero hre
  simpa only [LocalFactor.FiniteUnitaryEuler.denominator_eq_eval,
    LocalFactor.spectralParameter_eq_cpow, (E₀).q_eq, Complex.ofReal_natCast, spectralPoint]
    using he

include hπ hL in
/-- A matching imaginary twist supplies the zero at the last segment shift. -/
theorem discretePairLPolynomial_eval_zero_at_lastShift (z : ℂ) (hz : z.re = -|t₀ - t₁|)
    (hmatch : ∃ h : (D₁).rank = (D₀).rank, Nonempty
      (SmoothRep.twist (F.canonicalTopologicalData.determinantComplexPower (D₀).rank (Complex.I * (z.im : ℂ)))
        (F.canonicalTopologicalData.isOpen_ker_determinantComplexPower (D₀).rank (Complex.I * (z.im : ℂ))) (d i).base.obj ≅
          h ▸ (d j).base.obj)) :
    L.eval (spectralPoint F.canonicalTopologicalData.residueCardinality z) = 0 := by
  obtain ⟨hr, hmatch⟩ := hmatch
  rw [discretePairLPolynomial_eval ψ ν π d hπ i j hL]
  let k : Fin m := ⟨m - 1, by have := (D₀).length_pos; have := (D₁).length_pos; omega⟩
  apply Finset.prod_eq_zero (Finset.mem_univ k)
  have hw : z + ((t₀ + t₁ - k.val : ℝ) : ℂ) = Complex.I * (z.im : ℂ) := by
    apply Complex.ext
    · simp [k, lastShift (D₀).length (D₁).length (D₀).length_pos (D₁).length_pos, hz]
    · simp
  rw [hw]
  exact pairLPolynomial_of_cuspidal_match ψ ν hr (D₀).rank_pos (d i).base (d j).base _ hmatch
    (centeredSegmentBaseEulerFamily_certified F ψ ν d supercuspidalEqualRankLFactor i j)

end Langlands.NormalizedIntertwining
