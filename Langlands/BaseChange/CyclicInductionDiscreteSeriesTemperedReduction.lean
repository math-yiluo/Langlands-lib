import Langlands.BaseChange.CyclicInductionDiscreteSeriesTemperedStatement
import Langlands.BaseChange.CyclicInductionGenericUnitaryLiftHelpers
import Langlands.BaseChange.CyclicInductionKappaLiftSelfPairLFactorStatement
import Langlands.BaseChange.CyclicInductionKappaLiftUniqueStatement
import Langlands.BaseChange.PadicSquareIntegrableNotInduced
import Langlands.Global.Factors.GLPoleRegionTransport
import Langlands.LocalField.CharZeroPadicRealization
import Langlands.Representation.Category.Contragredient
import Langlands.Representation.CompactCoefficient.AdmissibleRetraction
import Langlands.Representation.CuspidalSupport.AssociationReduction
import Langlands.Representation.RankinSelberg.LocalFieldUnitaryGenericSelfPairTemperedStatement
import Langlands.Representation.RankinSelberg.SquareIntegrableLPolynomialNonvanishingProof

/-!
# Reduction: `κ`-lifts of discrete series are tempered

`CyclicInductionDiscreteSeriesTemperedReductionStatement` states that
`CyclicInductionDiscreteSeriesTemperedStatement` (Henniart–Herb 1995, 5.3, Corollary 2) follows
from four statements:

* `CyclicInductionDiscreteSeriesLiftStatement` (Henniart–Herb 8.1, Theorem (A)(i)): an
  irreducible square-integrable `τ` of `GL_m(E)` has an irreducible, unitarizable and generic
  `κ`-lift;
* `CyclicInductionKappaLiftUniqueStatement` (Henniart–Herb 3.11, Corollary): `κ`-lifts are
  unique up to isomorphism;
* `CyclicInductionKappaLiftSelfPairLFactorStatement` (Henniart–Herb 5.1, Theorem (b), with
  `τ' = τ̌`): `L(s, π × π̌) = ∏_k L(s, τ × (τ ∘ σ₀^k)ˇ)`;
* `RankinSelberg.LocalFieldUnitaryGenericSelfPairTemperedStatement`: an irreducible admissible
  unitarizable generic representation whose self-pair L-function has no pole with `Re s > 0` is
  tempered;

and `cyclicInductionDiscreteSeriesTempered_of_inputs` proves it. The pole-freeness of
`L(s, τ × (τ ∘ σ₀^k)ˇ)` in `Re s > 0` is proved here
(`localFieldSquareIntegrablePair_eval_ne_zero`) from the Library's nonvanishing theorem
`IsPadicSymmetricLPolynomial.eval_ne_zero_of_squareIntegrable` for p-adic fields. See the paired
Markdown.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open MeasureTheory HarmonicAnalysis GeneralLinear _root_.Polynomial

universe u v uV uW

section PairNonvanishing

/-- At the canonical topology of a p-adic field: the L-polynomial of `τ × τ̌'`, for irreducible
square-integrable `τ`, `τ'` of `GL_{r+1}`, has no zero in the open unit disk. -/
private theorem padicSquareIntegrablePair_eval_ne_zero {p : ℕ} [Fact p.Prime]
    (F : PadicField.{v} p) (r : ℕ) {V : Type uV} [AddCommGroup V] [Module ℂ V]
    {W : Type uW} [AddCommGroup W] [Module ℂ W]
    (τ : Representation ℂ (GeneralLinear (r + 1) F.Carrier) V)
    (τ' : Representation ℂ (GeneralLinear (r + 1) F.Carrier) W)
    (hi : τ.IsIrreducible) (hq : F.canonicalTopologicalData.IsSquareIntegrable τ)
    (hi' : τ'.IsIrreducible) (hq' : F.canonicalTopologicalData.IsSquareIntegrable τ')
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : letI := F.canonicalTopologicalData.topology; letI := borel F.Carrier
      AdditiveHaarMeasure F.Carrier) (Q : ℂ[X])
    (hQ : letI := F.canonicalTopologicalData.topology
      haveI := F.canonicalTopologicalData.generalLinearTopologicalGroup (r + 1)
      RankinSelberg.IsPadicSymmetricLPolynomial F ψ ν τ (smoothContragredient τ') Q)
    {z : ℂ} (hz : ‖z‖ < 1) : Q.eval z ≠ 0 := by
  let T := F.canonicalTopologicalData
  let := T.topology
  have := T.generalLinearTopologicalGroup (r + 1)
  have hiσ : (smoothContragredient τ').IsIrreducible :=
    CompactSplitting.isIrreducible_smoothContragredient (compactOpen_cofinal F T (r + 1)) τ'
      hq'.isAdmissible hi'
  exact hQ.eval_ne_zero_of_squareIntegrable hi hq hiσ
    (T.isSquareIntegrable_smoothContragredient τ' hq') hz

/-- The statement for arbitrary topological data of a p-adic field, with the all-field relations. -/
private theorem topologicalDataSquareIntegrablePair_eval_ne_zero {p : ℕ} [Fact p.Prime]
    (F : PadicField.{v} p) (T : F.TopologicalData) (r : ℕ) :
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    ∀ (V : Type uV) [AddCommGroup V] [Module ℂ V] (W : Type uW) [AddCommGroup W] [Module ℂ W]
      (τ : Representation ℂ (GeneralLinear (r + 1) F.Carrier) V)
      (τ' : Representation ℂ (GeneralLinear (r + 1) F.Carrier) W),
      τ.IsIrreducible → JacquetLanglands.IsSquareIntegrable τ →
      τ'.IsIrreducible → JacquetLanglands.IsSquareIntegrable τ' →
      ∀ (ψ : UnitaryAdditiveCharacter F.Carrier)
        (ν : letI := borel F.Carrier; AdditiveHaarMeasure F.Carrier) (Q : ℂ[X]),
        AllField.RankinSelberg.IsPadicRankLPolynomial ψ ν τ (smoothContragredient τ') Q →
        ∀ z : ℂ, ‖z‖ < 1 → Q.eval z ≠ 0 := by
  obtain rfl := T.eq_canonicalTopologicalData
  intro V _ _ W _ _ τ τ' hi hq hi' hq' ψ ν Q hQ z hz
  exact padicSquareIntegrablePair_eval_ne_zero F r τ τ' hi hq hi' hq' ψ ν Q hQ hz

/-- Over a nonarchimedean local field of characteristic zero, the L-polynomial `Q` of
`τ × τ̌'`, for irreducible square-integrable `τ`, `τ'` of `GL_n(K)`, has no zero in the open unit
disk: `L(s, τ × τ̌')` has no pole with `Re s > 0`. -/
theorem localFieldSquareIntegrablePair_eval_ne_zero (K : Type v) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [CharZero K] (n : ℕ) (hn : 0 < n)
    {V : Type uV} [AddCommGroup V] [Module ℂ V] {W : Type uW} [AddCommGroup W] [Module ℂ W]
    (τ : Representation ℂ (GeneralLinear n K) V) (τ' : Representation ℂ (GeneralLinear n K) W)
    (hi : τ.IsIrreducible) (hq : JacquetLanglands.IsSquareIntegrable τ)
    (hi' : τ'.IsIrreducible) (hq' : JacquetLanglands.IsSquareIntegrable τ')
    (ψ : UnitaryAdditiveCharacter K) (ν : letI := borel K; AdditiveHaarMeasure K) (Q : ℂ[X])
    (hQ : AllField.RankinSelberg.IsPadicRankLPolynomial ψ ν τ (smoothContragredient τ') Q)
    {z : ℂ} (hz : ‖z‖ < 1) : Q.eval z ≠ 0 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn.ne'
  exact topologicalDataSquareIntegrablePair_eval_ne_zero (CharZeroLocalField.padicField K)
    (CharZeroLocalField.topologicalData K) r V W τ τ' hi hq hi' hq' ψ ν Q hQ z hz

end PairNonvanishing

/-- `CyclicInductionDiscreteSeriesTemperedStatement` (Henniart–Herb 5.3, Corollary 2) follows
from the existence of unitarizable generic `κ`-lifts of discrete series (Henniart–Herb 8.1,
Theorem (A)(i)), the uniqueness of `κ`-lifts (Henniart–Herb 3.11, Corollary), the self-pair
L-factor identity of `κ`-lifts (Henniart–Herb 5.1, Theorem (b)) and the temperedness of
unitarizable generic representations whose self-pair L-function has no pole with `Re s > 0`. -/
def CyclicInductionDiscreteSeriesTemperedReductionStatement : Prop :=
  CyclicInductionDiscreteSeriesLiftStatement.{u, v, uV, uW} →
  CyclicInductionKappaLiftUniqueStatement.{u, v, uV, uV, uW} →
  CyclicInductionKappaLiftSelfPairLFactorStatement.{u, v, uV, uW} →
  RankinSelberg.LocalFieldUnitaryGenericSelfPairTemperedStatement.{u, uV} →
  CyclicInductionDiscreteSeriesTemperedStatement.{u, v, uV, uW}

/-- Proof of `CyclicInductionDiscreteSeriesTemperedReductionStatement`. Let `π'` be an
irreducible unitarizable generic `κ`-lift of `τ`; it is isomorphic to `π` by uniqueness. Write
`L(s, π' × π̌') = 1 / P(q_F^{-s})` with `P = ∏_k Q_k(X^f)`, where
`L(s, τ × (τ ∘ σ₀^k)ˇ) = 1 / Q_k(q_E^{-s})` and `q_E = q_F^f`, `f > 0`. The conjugates `τ ∘ σ₀^k`
are irreducible and square-integrable, so no `Q_k` vanishes in the open unit disk, hence neither
does `P`. Thus `π'` is tempered, and so is `π`. -/
theorem cyclicInductionDiscreteSeriesTempered_of_inputs :
    CyclicInductionDiscreteSeriesTemperedReductionStatement.{u, v, uV, uW} := by
  intro hLift hUniq hL hT F _ _ _ _ _ E _ _ _ _ _ _ _ σ₀ d m hcyc hm κ hκ hker b e₀ he₀ hσe₀ W _ _
    τ V _ _ π hπ A c hτirr hτ hπirr hlift
  have : CharZero E := charZero_of_algebra (F := F)
  -- an irreducible unitarizable generic `κ`-lift, isomorphic to `π`
  obtain ⟨V', _, _, π', hπ', A', c', hπ'irr, hπ'u, hπ'gen, hlift'⟩ :=
    hLift F E σ₀ d m hcyc hm κ hκ hker b e₀ he₀ hσe₀ W τ hτirr hτ
  obtain ⟨e⟩ := hUniq F E σ₀ d m hcyc hm κ hκ hker b e₀ he₀ hσe₀ W τ hτ.isAdmissible V' π' hπ'
    A' c' V π hπ A c hτirr hπ'irr hπirr hlift' hlift
  -- the self-pair identity
  obtain ⟨ψF, νF, ψE, νE, f, P, Q, hq, hP, hQ, hPQ⟩ :=
    hL F E σ₀ d m hcyc hm κ hκ hker b e₀ he₀ hσe₀ W τ V' π' hπ' A' c' hτirr hτ hπ'irr hlift'
  -- no `Q_k` vanishes in the open unit disk
  have hQnz : ∀ k < d, ∀ z : ℂ, ‖z‖ < 1 → (Q k).eval z ≠ 0 := fun k hk z hz =>
    localFieldSquareIntegrablePair_eval_ne_zero E m hm τ
      (τ.comp (entrywiseAut (σ₀ ^ k) m).toMonoidHom) hτirr hτ
      ((CuspidalSupport.isIrreducible_comp_mulEquiv_iff τ _).mpr hτirr)
      (isSquareIntegrable_comp_continuousMulEquiv_of τ (entrywiseAutContinuous (σ₀ ^ k) m) hτ)
      ψE νE (Q k) (hQ k hk) hz
  -- the residue degree is positive
  have hf : f ≠ 0 := by
    rintro rfl
    have := (LocalFieldData.ofInstances E).residueCardinality_gt_one
    rw [hq, pow_zero] at this
    exact lt_irrefl _ this
  have hPnz : ∀ z : ℂ, ‖z‖ < 1 → P.eval z ≠ 0 := by
    intro z hz
    rw [hPQ, eval_prod, Finset.prod_ne_zero_iff]
    intro k hk
    rw [eval_comp, eval_pow, eval_X]
    refine hQnz k (Finset.mem_range.mp hk) (z ^ f) ?_
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg z) hz hf
  have htemp := hT F (m * d) V' π' hπ'irr hπ' hπ'u hπ'gen ψF νF P hP hPnz
  exact (isTemperedRep_iff_of_equiv e).mp htemp

end Langlands.BaseChange
