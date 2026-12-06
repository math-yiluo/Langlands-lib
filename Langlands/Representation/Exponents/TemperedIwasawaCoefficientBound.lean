import Langlands.Representation.Exponents.WeakCartanCoefficientBound
import Langlands.Group.GL.IwasawaCartanComparison
import Langlands.Representation.Classification.TemperedExponentProof
import Langlands.LocalField.PadicResidueNormalization
import Langlands.Group.GL.CartanProof

/-!
# Coefficients of tempered representations of `GL_n` against the Iwasawa exponent

Every smooth coefficient `c` of a tempered representation of `GL_n(F)` satisfies, for every
`0 < ε ≤ 1/2`, a bound `|c(g)| ≤ C q ^ (-(1/2 - ε) ∑_{i<j} (μ_i - μ_j))`, where `μ` is the
Iwasawa exponent of `g = u ϖ^μ k`. This combines the tempered exponent criterion, the
subexponential Cartan coefficient bound and the Kostant inequality for `GL_n`. See the paired
Markdown.
-/

noncomputable section

open scoped BigOperators NNReal

namespace Langlands.TemperedIwasawaBound

open GeneralLinear PositiveSpherical IwasawaCartan Iwasawa

universe uF uV

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)

local instance temperedFieldTopology : TopologicalSpace F.Carrier :=
  F.canonicalTopologicalData.topology
local instance temperedFieldValuativeRel : ValuativeRel F.Carrier :=
  F.canonicalTopologicalData.valuativeRel
local instance temperedFieldLocal : IsNonarchimedeanLocalField F.Carrier :=
  F.canonicalTopologicalData.localField

/-! ### Comparison of the two integral structures -/

/-- The integers of the canonical discrete valuation are those of the valuative relation. -/
theorem discreteValuation_integer :
    F.canonicalTopologicalData.discreteValuation.integer =
      (ValuativeRel.valuation F.Carrier).integer := by
  ext x
  simp only [Valuation.mem_integer_iff]
  let e := IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt F.Carrier
  change e (ValuativeRel.valuation F.Carrier x) ≤ 1 ↔ _
  rw [← map_one e, e.strictMono.le_iff_le]

/-- `GL_{m+1}(𝒪)` in the form of the Iwasawa exponent lies in the standard integral subgroup
used by the Cartan cells. -/
theorem mem_cartanMaximalCompact {m : ℕ} {k : GeneralLinear (m + 1) F.Carrier}
    (hk : k ∈ PositiveSpherical.maximalCompact F.Carrier m) :
    k ∈ CartanQuotient.maximalCompact F.canonicalTopologicalData (m + 1) := by
  change k ∈ Conductor.integralSubgroup F.canonicalTopologicalData.discreteValuation.integer m
  rw [discreteValuation_integer]
  exact hk

/-- The uniformizer of the Cartan representatives has order one. -/
theorem ord_cartanUniformizer :
    FML.ord F.Carrier ((LocalFactor.PadicAbelian.uniformizerUnit F.canonicalTopologicalData :
      F.Carrierˣ) : F.Carrier) = 1 := by
  have h := FML.Padic.ord_eq_host_ord_of_ne_zero F.canonicalTopologicalData
    (LocalFactor.PadicAbelian.uniformizerUnit F.canonicalTopologicalData).ne_zero
  rw [LocalFactor.PadicAbelian.uniformizerUnit_ord] at h
  exact h.trans WithTop.coe_one

/-! ### Elementary facts on the degree -/

theorem degree_sub_const {n : ℕ} (lam : Fin n → ℤ) (c : ℤ) :
    CartanQuotient.degree (fun i => lam i - c) = CartanQuotient.degree lam := by
  simp only [CartanQuotient.degree]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun _ _ => by ring

theorem degree_nonneg_inner {n : ℕ} {lam : Fin n → ℤ} (h : Antitone lam) (i : Fin n) :
    0 ≤ ∑ j ∈ Finset.univ.filter (fun j => i < j), (lam i - lam j) :=
  Finset.sum_nonneg fun _ hj => sub_nonneg.mpr (h (le_of_lt (Finset.mem_filter.mp hj).2))

theorem sub_last_le_degree {m : ℕ} {lam : Fin (m + 1) → ℤ} (h : Antitone lam) :
    lam 0 - lam (Fin.last m) ≤ CartanQuotient.degree lam := by
  unfold CartanQuotient.degree
  calc lam 0 - lam (Fin.last m)
      ≤ ∑ j ∈ Finset.univ.filter (fun j => (0 : Fin (m + 1)) < j), (lam 0 - lam j) := by
        rcases Nat.eq_zero_or_pos m with hm | hm
        · subst hm
          have : (Fin.last 0) = (0 : Fin 1) := rfl
          rw [this, sub_self]
          exact degree_nonneg_inner h 0
        · refine Finset.single_le_sum (f := fun j => lam 0 - lam j)
            (fun j hj => sub_nonneg.mpr (h (le_of_lt (Finset.mem_filter.mp hj).2)))
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
          rw [Fin.lt_def]
          simp only [Fin.val_zero, Fin.val_last]
          exact hm
    _ ≤ _ := Finset.single_le_sum (f := fun i =>
          ∑ j ∈ Finset.univ.filter (fun j => i < j), (lam i - lam j))
        (fun i _ => degree_nonneg_inner h i) (Finset.mem_univ 0)

/-! ### The bound -/

/-- **Tempered coefficients against the Iwasawa exponent.** For a tempered representation `ρ`
of `GL_{m+1}(F)`, every smooth coefficient satisfies
`|ℓ(ρ(g) v)| ≤ C q ^ (-(1/2 - ε) ∑_{i<j} (μ_i - μ_j))` with `μ` the Iwasawa exponent of `g`, for
every `0 < ε ≤ 1/2`. -/
theorem exists_coefficient_le {m : ℕ} {V : Type uV} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (GeneralLinear (m + 1) F.Carrier) V)
    (htemp : F.canonicalTopologicalData.IsTempered ρ)
    {π : F.Carrierˣ} (hπ : FML.ord F.Carrier (π : F.Carrier) = 1)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 2) (v : V) (ℓ : SmoothDual ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ g : GeneralLinear (m + 1) F.Carrier,
      ‖ℓ.1 (ρ g v)‖ ≤ C * (LocalField.residueCardinality F.Carrier : ℝ) ^
        (-(1 / 2 - ε) * (CartanQuotient.degree (iwasawaExponent hπ g) : ℝ)) := by
  classical
  set T := F.canonicalTopologicalData with hT
  have hadm : IsAdmissible ρ := htemp.isAdmissible
  -- A unitary central character.
  obtain ⟨c, -⟩ : ∃ c : UnitaryCentralCharacter ρ, True := by
    have := T.generalLinearTopologicalGroup (m + 1)
    let := T.centralQuotientMeasurableSpace (m + 1)
    have := T.centralQuotientBorelSpace (m + 1)
    obtain ⟨μ, hμ⟩ := T.exists_isHaarMeasure_centralQuotient (m + 1)
    obtain ⟨c, -⟩ := (htemp μ).2
    exact ⟨c, trivial⟩
  let ω : F.Carrierˣ →* ℂˣ := c.character.comp GeneralLinear.scalarToCenter
  have hω : ∀ (a : F.Carrierˣ) (w : V), ρ (GeneralLinear.scalar a) w = (ω a : ℂ) • w :=
    fun a w => c.acts (GeneralLinear.scalarToCenter a) w
  have hωnorm : ∀ a : F.Carrierˣ, ‖(ω a : ℂ)‖ = 1 :=
    fun a => c.norm_eq_one (GeneralLinear.scalarToCenter a)
  -- The weak exponent bounds and the subexponential Cartan bound.
  have hweak : WeakCartanBound.WeakExponentHypothesis T ρ :=
    (glTemperedExponentCriterion p F T (m + 1) (Nat.succ_pos m) V ρ ω hadm hω).mp htemp
  set q : ℝ := (LocalField.residueCardinality F.Carrier : ℝ) with hqdef
  have hq1 : 1 < q := by
    rw [hqdef]
    exact_mod_cast LocalField.residueCardinality_gt_one F.Carrier
  have hq0 : 0 < q := zero_lt_one.trans hq1
  have hm0 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  set R : ℝ := q ^ (ε / ((m : ℝ) + 1)) with hRdef
  have hR : 1 < R := Real.one_lt_rpow hq1 (div_pos hε hm0)
  obtain ⟨C, hC, hbound⟩ :=
    WeakCartanBound.exists_coefficient_bound T (Nat.succ_pos m) ρ hadm hweak v ℓ hR
  refine ⟨C, hC, fun g => ?_⟩
  -- A Cartan decomposition for the uniformizer of the Cartan representatives.
  set πT := LocalFactor.PadicAbelian.uniformizerUnit T with hπTdef
  have hπT : FML.ord F.Carrier (πT : F.Carrier) = 1 := ord_cartanUniformizer F
  obtain ⟨lam, hanti, k₁, hk₁, k₂, hk₂, hg⟩ :=
    Cartan.exists_cartan (isUniformizingElement_of_ord_eq_one hπT) (m + 1) g
  have hk₁' : k₁ ∈ PositiveSpherical.maximalCompact F.Carrier m := hk₁
  have hk₂' : k₂ ∈ PositiveSpherical.maximalCompact F.Carrier m := hk₂
  have hdeg : CartanQuotient.degree (iwasawaExponent hπ g) ≤ CartanQuotient.degree lam := by
    rw [iwasawaExponent_eq_of_ord_eq_one hπ hπT g, hg]
    exact degree_iwasawaExponent_le hπT hk₁' hk₂' hanti
  -- Normalization of the exponent modulo the center.
  set c₀ := lam (Fin.last m) with hc₀
  set lam' : Fin (m + 1) → ℤ := fun i => lam i - c₀ with hlam'
  have hnorm : CartanQuotient.Normalized lam' := by
    refine ⟨fun i j hij => ?_, fun i => ?_, ⟨Fin.last m, ?_⟩⟩
    · simp only [hlam']
      linarith [hanti hij]
    · simp only [hlam']
      linarith [hanti (Fin.le_last i)]
    · simp only [hlam', hc₀, sub_self]
  have hscalar : torus πT (fun _ : Fin (m + 1) => c₀) = GeneralLinear.scalar (πT ^ c₀) := by
    apply Units.ext
    rw [torus_val, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply]
  have hsplit : torus πT lam = torus πT lam' * GeneralLinear.scalar (πT ^ c₀) := by
    rw [← hscalar, ← torus_add]
    congr 1
    funext i
    simp only [hlam', Pi.add_apply]
    ring
  have hg' : g = GeneralLinear.scalar (πT ^ c₀) *
      (k₁ * CartanQuotient.representative T lam' * k₂) := by
    have hrep : CartanQuotient.representative T lam' = torus πT lam' := rfl
    rw [hg, hsplit, hrep]
    have hcomm : ∀ h : GeneralLinear (m + 1) F.Carrier,
        h * GeneralLinear.scalar (πT ^ c₀) = GeneralLinear.scalar (πT ^ c₀) * h :=
      fun h => (Matrix.GeneralLinearGroup.scalar_commute _ h).symm
    simp only [mul_assoc]
    rw [← hcomm k₂, ← mul_assoc (torus πT lam'), ← mul_assoc k₁]
    exact hcomm _
  have hcoef : ‖ℓ.1 (ρ g v)‖ = ‖ℓ.1 (ρ (k₁ * CartanQuotient.representative T lam' * k₂) v)‖ := by
    rw [hg', map_mul, Module.End.mul_apply, hω, map_smul, norm_smul, hωnorm, one_mul]
  have hP1 := hbound lam' hnorm k₁ (mem_cartanMaximalCompact F hk₁') k₂
    (mem_cartanMaximalCompact F hk₂')
  rw [hcoef]
  refine hP1.trans ?_
  -- The comparison of the two majorants.
  set D : ℤ := CartanQuotient.degree lam' with hD
  have hDlam : D = CartanQuotient.degree lam := degree_sub_const lam c₀
  have hdelta : Real.sqrt (CartanQuotient.delta T lam') = q ^ (-(D : ℝ) / 2) := by
    rw [CartanQuotient.delta, Real.sqrt_eq_rpow, ← T.general_residueCardinality_eq, ← hqdef,
      ← Real.rpow_intCast, ← Real.rpow_mul hq0.le]
    congr 1
    push_cast
    ring
  have hheight : Real.rpow R (CartanQuotient.height lam' - 1) =
      q ^ (ε / ((m : ℝ) + 1) * ∑ i, ((|lam' i| : ℤ) : ℝ)) := by
    rw [CartanQuotient.height, add_sub_cancel_left, hRdef]
    show (q ^ (ε / ((m : ℝ) + 1))) ^ (((∑ i, |lam' i|) : ℤ) : ℝ) = _
    rw [← Real.rpow_mul hq0.le, Int.cast_sum]
  -- `∑ |λ'_i| ≤ (m + 1) D`.
  have hsum : ∑ i, ((|lam' i| : ℤ) : ℝ) ≤ ((m : ℝ) + 1) * (D : ℝ) := by
    have h0 : lam' 0 ≤ D := by
      have := sub_last_le_degree hnorm.1
      have hl : lam' (Fin.last m) = 0 := by simp [hlam', hc₀]
      rw [hl, sub_zero] at this
      exact this
    have hle : ∀ i ∈ Finset.univ, ((|lam' i| : ℤ) : ℝ) ≤ (D : ℝ) := by
      intro i _
      rw [abs_of_nonneg (hnorm.2.1 i)]
      exact_mod_cast (hnorm.1 (Fin.zero_le i)).trans h0
    have := Finset.sum_le_card_nsmul Finset.univ _ _ hle
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at this
    exact this
  rw [hdelta, hheight, mul_assoc, ← Real.rpow_add hq0]
  refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq1.le ?_) hC.le
  have hdeg' : (CartanQuotient.degree (iwasawaExponent hπ g) : ℝ) ≤ (D : ℝ) := by
    rw [hDlam]
    exact_mod_cast hdeg
  have h1 : ε / ((m : ℝ) + 1) * ∑ i, ((|lam' i| : ℤ) : ℝ) ≤ ε * (D : ℝ) := by
    calc ε / ((m : ℝ) + 1) * ∑ i, ((|lam' i| : ℤ) : ℝ)
        ≤ ε / ((m : ℝ) + 1) * (((m : ℝ) + 1) * (D : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum (div_pos hε hm0).le
      _ = ε * (D : ℝ) := by field_simp
  have h2 : (1 / 2 - ε) * (CartanQuotient.degree (iwasawaExponent hπ g) : ℝ) ≤
      (1 / 2 - ε) * (D : ℝ) :=
    mul_le_mul_of_nonneg_left hdeg' (by linarith)
  linarith

end Langlands.TemperedIwasawaBound
