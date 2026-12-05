import Langlands.BaseChange.CyclicInductionGenericUnitaryLiftHelpers
import Langlands.BaseChange.CyclicInductionKappaLiftSelfPairLFactorStatement
import Langlands.BaseChange.CyclicInductionKappaLiftSupercuspidalStatement
import Langlands.BaseChange.CyclicInductionTwistLiftProof
import Langlands.BaseChange.SigmaOrbitConjugates
import Langlands.BaseChange.TwistedSupercuspidalEllipticNonvanishingReduction
import Langlands.LocalField.LocalFieldArithmetic
import Langlands.Representation.Classification.SupercuspidalTwist
import Langlands.Representation.CuspidalSupport.AssociationReduction
import Langlands.Representation.RankinSelberg.LocalFieldSelfPairPoleStatements
import Langlands.Representation.RankinSelberg.PoleOrderResidueDegree
import Langlands.Representation.Twist.AdmissibilityProof
import Langlands.Representation.Twist.SubquotientProof

/-!
# Reduction: `κ`-lifts of supercuspidals with trivial stabilizer are supercuspidal

`CyclicInductionKappaLiftSupercuspidalReductionStatement` states that
`CyclicInductionKappaLiftSupercuspidalStatement` (Henniart–Herb 1995, Proposition 5.5, for a
trivial stabilizer) follows from four statements:

* `CyclicInductionDiscreteSeriesTemperedStatement` (Henniart–Herb 5.3, Corollary 2): a `κ`-lift
  of an irreducible square-integrable representation is tempered;
* `CyclicInductionKappaLiftSelfPairLFactorStatement` (Henniart–Herb 5.1, Theorem (b), with
  `τ' = τ̌`): `L(s, π × π̌) = ∏_k L(s, τ × (τ ∘ σ₀^k)ˇ)`;
* `RankinSelberg.LocalFieldTemperedSelfPairSupercuspidalityStatement` (JPSS 1983, (8.1), (8.2)
  and (8.4)): a tempered `π` whose self-pair L-function has at most a simple pole at `s = 0` and
  no pole at `s = -1` is supercuspidal;
* `RankinSelberg.LocalFieldSupercuspidalPairPolesStatement` (JPSS 1983, Proposition (8.1)): the
  poles of `L(s, τ × τ̌')` for square-integrable supercuspidals of the same rank;

and `cyclicInductionKappaLiftSupercuspidal_of_inputs` proves it. This is the argument of
Henniart–Herb, proof of Proposition 5.5 (printed pp. 152–153), for `d₁ = 1`. See the paired
Markdown.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open MeasureTheory HarmonicAnalysis GeneralLinear _root_.Polynomial

universe u v uV uW

section Twist

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- The determinant norm of the local-field data of `K` given by its instances is
`JacquetLanglands.determinantNorm`: both use the residue-normalized absolute value. -/
theorem determinantNorm_ofInstances_eq (n : ℕ) :
    (LocalFieldData.ofInstances K).determinantNorm n = JacquetLanglands.determinantNorm K n :=
  MonoidHom.ext fun g => Units.ext <| NNReal.eq <| by
    rw [LocalFieldData.determinantNorm_coe, JacquetLanglands.determinantNorm_coe,
      TwistedLocalDescent.normalizedAbs_ofInstances]

/-- The kernel of `g ↦ |det g|^s` is open in `GL_n(K)`. -/
theorem isOpen_ker_realPowerCharacter_determinantNorm (n : ℕ) (s : ℝ) :
    IsOpen ((realPowerCharacter (JacquetLanglands.determinantNorm K n) s).ker :
      Set (GeneralLinear n K)) :=
  isOpen_ker_realPowerCharacter _ (JacquetLanglands.isOpen_determinantNorm_ker K n) s

/-- Admissibility is preserved and reflected by the twist by `|det|^s`. -/
theorem isAdmissible_realPowerTwist_determinantNorm_iff {n : ℕ} (s : ℝ) {X : Type uV}
    [AddCommGroup X] [Module ℂ X] (ρ : Representation ℂ (GeneralLinear n K) X) :
    IsAdmissible (realPowerTwist (JacquetLanglands.determinantNorm K n) s ρ) ↔ IsAdmissible ρ :=
  isAdmissible_twist_iff _ ρ (isOpen_ker_realPowerCharacter_determinantNorm n s)

/-- Supercuspidality is preserved and reflected by the twist by `|det|^s`. -/
theorem isSupercuspidal_realPowerTwist_determinantNorm_iff {n : ℕ} (s : ℝ) {X : Type uV}
    [AddCommGroup X] [Module ℂ X] (ρ : Representation ℂ (GeneralLinear n K) X) :
    IsSupercuspidal (realPowerTwist (JacquetLanglands.determinantNorm K n) s ρ) ↔
      IsSupercuspidal ρ := by
  refine isSupercuspidal_twist_iff _ (isOpen_ker_realPowerCharacter_determinantNorm n s)
    (fun g hg => ker_le_realPowerCharacter_ker _ s ?_) ρ
  rw [MonoidHom.mem_ker] at hg ⊢
  change Plancherel.fieldNormUnits K (determinant g) = 1
  rw [hg, map_one]

end Twist

/-- `CyclicInductionKappaLiftSupercuspidalStatement` follows from the temperedness of `κ`-lifts of
discrete series, the self-pair L-factor identity of `κ`-lifts, the self-pair supercuspidality
criterion for tempered representations and the poles of pairs of supercuspidals. -/
def CyclicInductionKappaLiftSupercuspidalReductionStatement : Prop :=
  CyclicInductionDiscreteSeriesTemperedStatement.{u, v, uV, uW} →
    CyclicInductionKappaLiftSelfPairLFactorStatement.{u, v, uV, uW} →
    RankinSelberg.LocalFieldTemperedSelfPairSupercuspidalityStatement.{u, uV} →
    RankinSelberg.LocalFieldSupercuspidalPairPolesStatement.{v, uW, uW} →
    CyclicInductionKappaLiftSupercuspidalStatement.{u, v, uV, uW}

/-- Proof of `CyclicInductionKappaLiftSupercuspidalReductionStatement` (Henniart–Herb,
Proposition 5.5, for `d₁ = 1`). Twist `τ` by `|det|^t` to an irreducible square-integrable `τ₀`
and `π` correspondingly to the `κ`-lift `π₀` of `τ₀`; `π₀` is tempered. Write
`L(s, π₀ × π̌₀) = 1 / P(q_F^{-s})` with `P = ∏_k Q_k(X^f)` and
`L(s, τ₀ × (τ₀ ∘ σ₀^k)ˇ) = 1 / Q_k(q_E^{-s})`. Each `Q_k` is nonzero at `q_E`, and `1` is a root
of `Q_k` only for `k = 0`, simply, since `τ₀` is isomorphic to none of its conjugates
`τ₀ ∘ σ₀^k`, `0 < k < d`. Hence `P(q_F) ≠ 0` and `1` is at most a simple root of `P`, so `π₀`
is supercuspidal, and so is `π`. -/
theorem cyclicInductionKappaLiftSupercuspidal_of_inputs :
    CyclicInductionKappaLiftSupercuspidalReductionStatement.{u, v, uV, uW} := by
  intro hT hL hC hR F _ _ _ _ _ E _ _ _ _ _ _ _ σ₀ d m hcyc hm κ hκ hker b e₀ he₀ hσe₀ W _ _ τ
    hτ hτirr hstab V _ _ π hπ A c hπirr hlift
  have : CharZero E := charZero_of_algebra (F := F)
  -- the square-integrable twist
  obtain ⟨t, hτ₀irr, hτ₀sq⟩ := exists_isSquareIntegrable_realPowerTwist hm τ hτirr hτ
  rw [determinantNorm_ofInstances_eq] at hτ₀irr hτ₀sq
  set τ₀ := realPowerTwist (JacquetLanglands.determinantNorm E m) t τ with hτ₀
  set π₀ := realPowerTwist (JacquetLanglands.determinantNorm F (m * d)) t π with hπ₀
  have hπ₀adm : IsAdmissible π₀ := (isAdmissible_realPowerTwist_determinantNorm_iff t π).mpr hπ
  have hπ₀irr : π₀.IsIrreducible := (isIrreducible_twist_iff _ π).mpr hπirr
  have hlift₀ := hlift.realPowerTwist t hτ₀sq.isAdmissible hπ₀adm
  have hτ₀sc : IsSupercuspidal τ₀ := (isSupercuspidal_realPowerTwist_determinantNorm_iff t τ).mpr hτ
  -- temperedness and the self-pair identity
  have hπ₀temp := hT F E σ₀ d m hcyc hm κ hκ hker b e₀ he₀ hσe₀ W τ₀ V π₀ hπ₀adm A c hτ₀irr
    hτ₀sq hπ₀irr hlift₀
  obtain ⟨ψF, νF, ψE, νE, f, P, Q, hq, hP, hQ, hPQ⟩ :=
    hL F E σ₀ d m hcyc hm κ hκ hker b e₀ he₀ hσe₀ W τ₀ V π₀ hπ₀adm A c hτ₀irr hτ₀sq hπ₀irr
      hlift₀
  -- the poles of the pairs `τ₀ × (τ₀ ∘ σ₀^k)ˇ`
  have hpoles : ∀ k < d,
      (Q k).eval ((LocalFieldData.ofInstances E).residueCardinality : ℂ) ≠ 0 ∧
        (Q k).rootMultiplicity 1 ≤ 1 ∧
        ((Q k).IsRoot 1 ↔ Nonempty (τ₀.Equiv (τ₀.comp (entrywiseAut (σ₀ ^ k) m).toMonoidHom))) :=
    fun k hk => hR E m hm W W τ₀ (τ₀.comp (entrywiseAut (σ₀ ^ k) m).toMonoidHom) hτ₀irr hτ₀sc
      hτ₀sq ((CuspidalSupport.isIrreducible_comp_mulEquiv_iff τ₀ _).mpr hτ₀irr)
      (isSupercuspidal_comp_entrywiseAut (σ₀ ^ k) τ₀ hτ₀sc)
      (isSquareIntegrable_comp_continuousMulEquiv_of τ₀ (entrywiseAutContinuous (σ₀ ^ k) m)
        hτ₀sq) ψE νE (Q k) (hQ k hk)
  have hnotroot : ∀ k < d, k ≠ 0 → ¬ (Q k).IsRoot 1 := by
    intro k hk hk0 hroot
    obtain ⟨e⟩ := ((hpoles k hk).2.2).mp hroot
    apply hstab k (Nat.pos_of_ne_zero hk0) hk
    have e' := realPowerTwistEquiv (JacquetLanglands.determinantNorm E m) (-t) e
    rw [hτ₀, realPowerTwist_comp_entrywiseAut, realPowerTwist_neg_cancel,
      realPowerTwist_neg_cancel] at e'
    exact ⟨e'⟩
  -- the residue degree is positive
  have hf : f ≠ 0 := by
    rintro rfl
    have := (LocalFieldData.ofInstances E).residueCardinality_gt_one
    rw [hq, pow_zero] at this
    exact lt_irrefl _ this
  have hfac : ∀ k ∈ Finset.range d, (Q k).comp (X ^ f) ≠ 0 :=
    Finset.prod_ne_zero_iff.mp (hPQ ▸ hP.ne_zero)
  -- the self-pair criterion
  have hmult : P.rootMultiplicity 1 ≤ 1 := by
    have hsum := RankinSelberg.lPolynomialPoleOrderAtZero_prod (Finset.range d)
      (fun k => (Q k).comp (X ^ f)) hfac
    simp only [RankinSelberg.lPolynomialPoleOrderAtZero] at hsum
    rw [hPQ, hsum]
    have hterm : ∀ k ∈ Finset.range d,
        ((Q k).comp (X ^ f)).rootMultiplicity 1 = if k = 0 then (Q k).rootMultiplicity 1 else 0 := by
      intro k hk
      rw [RankinSelberg.rootMultiplicity_one_comp_X_pow (Q k) (Nat.cast_ne_zero.mpr hf)]
      split_ifs with hk0
      · rfl
      · exact rootMultiplicity_eq_zero (hnotroot k (Finset.mem_range.mp hk) hk0)
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (Finset.range d) 0]
    split_ifs with h0
    · exact (hpoles 0 (Finset.mem_range.mp h0)).2.1
    · exact zero_le_one
  have heval : P.eval ((LocalFieldData.ofInstances F).residueCardinality : ℂ) ≠ 0 := by
    rw [hPQ, eval_prod, Finset.prod_ne_zero_iff]
    intro k hk
    rw [eval_comp, eval_pow, eval_X, ← Nat.cast_pow, ← hq]
    exact (hpoles k (Finset.mem_range.mp hk)).1
  have hmd : 0 < m * d := Nat.mul_pos hm (Nat.pos_of_ne_zero fun hd => by
    subst hd
    exact absurd hP (by simp [AllField.RankinSelberg.IsPadicRankLPolynomial]))
  have hπ₀sc := hC F (m * d) hmd V π₀ hπ₀irr hπ₀temp ψF νF P hP hmult heval
  exact (isSupercuspidal_realPowerTwist_determinantNorm_iff t π).mp hπ₀sc

end Langlands.BaseChange
