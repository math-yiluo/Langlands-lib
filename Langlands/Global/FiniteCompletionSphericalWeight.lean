import Langlands.Group.GL.PositiveIntertwiningSpherical
import Langlands.Global.Factors.CuspidalPairCompletedEquationReduction
import Langlands.Global.AdelesSecondCountable
import Langlands.LocalField.PadicResidueNormalization

/-! # Positive spherical weights at the finite completions of a number field

For a finite place `v` of a number field `F` with completion `F_v`, absolute norm `q_v = N(v)`
and a real vector `s`, the function `b k ↦ ∏_i ‖b_(i i)‖ ^ s_i` on `GL_(m+1)(F_v)`, for `b`
upper triangular and `k ∈ GL_(m+1)(𝒪_v)`, is the positive spherical function of the exponent
character `λ ↦ q_v ^ (-∑_i s_i λ_i)`. When `s_i - s_j > j - i` for every inversion `(i, j)` of a
permutation `w`, its integral over `U ∩ w U⁻ w⁻¹` against `w⁻¹` converges: this is the
`p`-adic case of the Gindikin–Karpelevich convergence criterion, here deduced from
`Langlands.GeneralLinear.PositiveSpherical.intertwining_spherical_lt_top`.
-/

noncomputable section

open MeasureTheory NumberField Matrix
open scoped BigOperators ENNReal NNReal

namespace Langlands.Global.FiniteCompletionSphericalWeight

open Langlands.GeneralLinear Langlands.GeneralLinear.PositiveSpherical
open Langlands.GeneralLinear.Iwasawa Langlands.Global.CompletionPadic

universe u

variable {F : Type u} [Field F] [NumberField F]

/-! ### Local structures on the completions -/

local instance completionValuativeRel (v : FinitePlace F) : ValuativeRel (FiniteCompletion F v) :=
  (topologicalData v).valuativeRel

local instance completionLocalField (v : FinitePlace F) :
    IsNonarchimedeanLocalField (FiniteCompletion F v) :=
  (topologicalData v).localField

local instance completionMeasurableSpace (v : FinitePlace F) :
    MeasurableSpace (FiniteCompletion F v) := borel _

local instance completionBorelSpace (v : FinitePlace F) : BorelSpace (FiniteCompletion F v) :=
  ⟨rfl⟩

local instance completionSecondCountable (v : FinitePlace F) :
    SecondCountableTopology (FiniteCompletion F v) :=
  finiteCompletion_secondCountableTopology F v

/-- The valuation integers of `F_v` are the completed integers `𝒪_v`. -/
theorem mem_integer_iff (v : FinitePlace F) (x : FiniteCompletion F v) :
    x ∈ (ValuativeRel.valuation (FiniteCompletion F v)).integer ↔
      x ∈ v.adicCompletionIntegers F := by
  rw [IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers,
    ← Valued.toNormedField.norm_le_one_iff]
  exact HeckeEulerProduct.mem_integers_iff v x

/-- An element of valuation one has norm one. -/
theorem norm_eq_one_of_valuation_eq_one (v : FinitePlace F) {x : FiniteCompletion F v}
    (h : ValuativeRel.valuation (FiniteCompletion F v) x = 1) : ‖x‖ = 1 := by
  have hx : x ≠ 0 := by
    rintro rfl
    simp at h
  have h1 : ‖x‖ ≤ 1 := (HeckeEulerProduct.mem_integers_iff v x).1 (by
    change ValuativeRel.valuation (FiniteCompletion F v) x ≤ 1
    exact h.le)
  have h2 : ‖x⁻¹‖ ≤ 1 := (HeckeEulerProduct.mem_integers_iff v x⁻¹).1 (by
    change ValuativeRel.valuation (FiniteCompletion F v) x⁻¹ ≤ 1
    rw [map_inv₀, h, inv_one])
  rw [norm_inv, inv_le_one₀ (norm_pos_iff.2 hx)] at h2
  exact le_antisymm h1 h2

/-- `GL_(m+1)(𝒪_v)`, in terms of the entries of a matrix and of its inverse. -/
theorem mem_maximalCompact_iff (v : FinitePlace F) {m : ℕ}
    {k : GeneralLinear (m + 1) (FiniteCompletion F v)} :
    k ∈ maximalCompact (FiniteCompletion F v) m ↔
      (∀ i j, k i j ∈ v.adicCompletionIntegers F) ∧
        ∀ i j, (k⁻¹ : GeneralLinear (m + 1) (FiniteCompletion F v)) i j ∈
          v.adicCompletionIntegers F := by
  rw [maximalCompact, Conductor.mem_integralSubgroup]
  simp only [mem_integer_iff]

/-- The group `GL_(m+1)(𝒪_v)` of matrices over `F_v` whose entries and those of whose inverse lie
in `𝒪_v`. -/
def integralGL (v : FinitePlace F) (m : ℕ) : Subgroup (GeneralLinear (m + 1) (FiniteCompletion F v)) :=
  maximalCompact (FiniteCompletion F v) m

theorem mem_integralGL_iff (v : FinitePlace F) {m : ℕ}
    {k : GeneralLinear (m + 1) (FiniteCompletion F v)} :
    k ∈ integralGL v m ↔
      (∀ i j, k i j ∈ v.adicCompletionIntegers F) ∧
        ∀ i j, (k⁻¹ : GeneralLinear (m + 1) (FiniteCompletion F v)) i j ∈
          v.adicCompletionIntegers F :=
  mem_maximalCompact_iff v

/-- The diagonal entries of an upper triangular matrix in `GL_(m+1)(𝒪_v)` have norm one. -/
theorem norm_diag_eq_one_of_mem_integralGL (v : FinitePlace F) {m : ℕ}
    {b : GeneralLinear (m + 1) (FiniteCompletion F v)} (hb : b.val.IsUpperTriangular)
    (hbk : b ∈ integralGL v m) (i : Fin (m + 1)) : ‖b i i‖ = 1 :=
  norm_eq_one_of_valuation_eq_one v (valuation_diag_eq_one _ hbk hb i)

/-! ### The uniformizer and the absolute norm -/

/-- The uniformizer of `topologicalData v`, as a unit of `F_v`. -/
def uniformizer (v : FinitePlace F) : (FiniteCompletion F v)ˣ :=
  LocalFactor.PadicAbelian.uniformizerUnit (topologicalData v)

theorem ord_uniformizer (v : FinitePlace F) :
    FML.ord (FiniteCompletion F v)
      ((uniformizer v : (FiniteCompletion F v)ˣ) : FiniteCompletion F v) = 1 := by
  have h := FML.Padic.ord_eq_host_ord_of_ne_zero (topologicalData v)
    (LocalFactor.PadicAbelian.uniformizerUnit (topologicalData v)).ne_zero
  rw [LocalFactor.PadicAbelian.uniformizerUnit_ord] at h
  exact h.trans WithTop.coe_one

/-- The absolute norm `q_v = N(v)`, as a nonnegative real number. -/
abbrev absNorm (v : FinitePlace F) : ℝ≥0 :=
  (Ideal.absNorm v.asIdeal : ℝ≥0)

theorem one_lt_absNorm (v : FinitePlace F) : 1 < absNorm v := by
  have h := CuspidalPairEulerConvergence.two_le_residueCardinality v
  rw [CuspidalPairEulerConvergence.residueCardinality_eq_absNorm] at h
  exact_mod_cast (by omega : 1 < Ideal.absNorm v.asIdeal)

theorem absNorm_pos (v : FinitePlace F) : 0 < absNorm v :=
  zero_lt_one.trans (one_lt_absNorm v)

theorem norm_uniformizer (v : FinitePlace F) :
    ‖((uniformizer v : (FiniteCompletion F v)ˣ) : FiniteCompletion F v)‖ =
      ((absNorm v : ℝ))⁻¹ := by
  rw [uniformizer, HeckeEulerProduct.norm_uniformizerUnit, NNReal.coe_natCast]

theorem residueCardinality_eq_absNorm (v : FinitePlace F) :
    LocalField.residueCardinality (FiniteCompletion F v) = Ideal.absNorm v.asIdeal :=
  CuspidalPairEulerConvergence.residueCardinality_eq_absNorm v

/-! ### The exponent character and the finite weight -/

/-- The exponent character `λ ↦ q_v ^ (-∑_i s_i λ_i)`. -/
def character (v : FinitePlace F) {m : ℕ} (s : Fin (m + 1) → ℝ) : ExponentCharacter m where
  toFun lam := Units.mk0 (absNorm v ^ (-∑ i, s i * (Multiplicative.toAdd lam i : ℝ)))
    (NNReal.rpow_pos (absNorm_pos v)).ne'
  map_one' := by
    ext
    simp
  map_mul' a b := by
    ext
    simp only [toAdd_mul, Pi.add_apply, Int.cast_add, mul_add, Finset.sum_add_distrib, neg_add,
      Units.val_mk0, Units.val_mul]
    rw [NNReal.rpow_add (absNorm_pos v).ne']

theorem coe_character (v : FinitePlace F) {m : ℕ} (s : Fin (m + 1) → ℝ) (lam : Fin (m + 1) → ℤ) :
    ((character v s (Multiplicative.ofAdd lam) : ℝ≥0) : ℝ) =
      (absNorm v : ℝ) ^ (-∑ i, s i * (lam i : ℝ)) := by
  simp [character, NNReal.coe_rpow]

/-- The finite weight on `GL_(m+1)(F_v)`: the positive spherical function of `character v s`,
equal to `∏_i ‖b_(i i)‖ ^ s_i` on `b k` with `b` upper triangular and `k ∈ GL_(m+1)(𝒪_v)`. -/
def finiteWeight (v : FinitePlace F) {m : ℕ} (s : Fin (m + 1) → ℝ)
    (g : GeneralLinear (m + 1) (FiniteCompletion F v)) : ℝ :=
  (spherical (ord_uniformizer v) (character v s) g).toReal

theorem finiteWeight_nonneg (v : FinitePlace F) {m : ℕ} (s : Fin (m + 1) → ℝ)
    (g : GeneralLinear (m + 1) (FiniteCompletion F v)) : 0 ≤ finiteWeight v s g :=
  ENNReal.toReal_nonneg

/-! ### Values on upper triangular times integral matrices -/

/-- The norm of a diagonal entry of an upper triangular matrix `b = u ϖ^λ k` is `q_v ^ (-λ_i)`. -/
theorem norm_diag_eq {m : ℕ} (v : FinitePlace F) {b : GeneralLinear (m + 1) (FiniteCompletion F v)}
    (hb : b.val.IsUpperTriangular) (i : Fin (m + 1)) :
    ‖b i i‖ = (absNorm v : ℝ) ^
      (-(exponent (isUniformizingElement_of_ord_eq_one (ord_uniformizer v)) b i : ℝ)) := by
  set hϖ := isUniformizingElement_of_ord_eq_one (ord_uniformizer v)
  set π := uniformizer v
  set lam := exponent hϖ b
  obtain ⟨u, hu, k, hk, hbk⟩ := exists_eq_exponent hϖ b
  have ht : (torus π lam).val.IsUpperTriangular := by
    rw [torus_val]
    exact Matrix.blockTriangular_diagonal _
  have hti : ((torus π lam)⁻¹).val.IsUpperTriangular := by
    rw [torus_inv_val]
    exact Matrix.blockTriangular_diagonal _
  have hui : (u⁻¹).val.IsUpperTriangular := ((upperUnipotent (m + 1) _).inv_mem hu).1
  have hkeq : k = (torus π lam)⁻¹ * u⁻¹ * b := by
    have h : b = u * torus π lam * k := hbk
    calc k = (torus π lam)⁻¹ * u⁻¹ * (u * torus π lam * k) := by group
      _ = _ := by rw [← h]
  have hkU : k.val.IsUpperTriangular := by
    rw [hkeq, Units.val_mul, Units.val_mul]
    exact (hti.mul hui).mul hb
  have hk1 : ‖k i i‖ = 1 :=
    norm_eq_one_of_valuation_eq_one v (valuation_diag_eq_one _ hk hkU i)
  have hbii : b i i = ((π ^ lam i : (FiniteCompletion F v)ˣ) : FiniteCompletion F v) * k i i := by
    have h : b.val = u.val * (torus π lam).val * k.val := by
      rw [hbk, Units.val_mul, Units.val_mul]
    change b.val i i = _
    rw [h, upperTriangular_mul_apply_self (hu.1.mul ht) hkU,
      upperTriangular_mul_apply_self hu.1 ht, hu.2 i, one_mul, torus_val, diagonal_apply_eq]
  rw [hbii, norm_mul, hk1, mul_one, Units.val_zpow_eq_zpow_val, norm_zpow, norm_uniformizer,
    Real.rpow_neg (NNReal.coe_nonneg _), Real.rpow_intCast, _root_.inv_zpow]

/-- On `b k`, with `b` upper triangular and `k ∈ GL_(m+1)(𝒪_v)`, the finite weight is
`∏_i ‖b_(i i)‖ ^ s_i`. -/
theorem finiteWeight_upperTriangular_mul {m : ℕ} (v : FinitePlace F) (s : Fin (m + 1) → ℝ)
    {b k : GeneralLinear (m + 1) (FiniteCompletion F v)} (hb : b.val.IsUpperTriangular)
    (hk : k ∈ integralGL v m) :
    finiteWeight v s (b * k) = ∏ i, ‖b i i‖ ^ s i := by
  have hq : (0 : ℝ) < absNorm v := absNorm_pos v
  rw [finiteWeight, spherical_mul_integral _ _ _ hk]
  change ((character v s (Multiplicative.ofAdd (exponent
    (isUniformizingElement_of_ord_eq_one (ord_uniformizer v)) b)) : ℝ≥0) : ℝ≥0∞).toReal = _
  rw [ENNReal.coe_toReal, coe_character, ← Finset.sum_neg_distrib, Real.rpow_sum_of_pos hq]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [norm_diag_eq v hb i, ← Real.rpow_mul hq.le]
  ring_nf

/-! ### The convergence condition -/

/-- The convergence condition of the intertwining integral for `w`, from `s_i - s_j > j - i` at
the inversions `(i, j)` of `w`. -/
theorem rootCondition {m : ℕ} (v : FinitePlace F) {s : Fin (m + 1) → ℝ}
    {w : Equiv.Perm (Fin (m + 1))}
    (hs : ∀ i j : Fin (m + 1), i < j → w j < w i → ((j : ℕ) : ℝ) - (i : ℕ) < s i - s j) :
    RootCondition (FiniteCompletion F v) w (character v s) := by
  intro i j hij hw
  have hq : (0 : ℝ) < absNorm v := absNorm_pos v
  have hsum : ∑ k, s k * (((Pi.single i (1 : ℤ) - Pi.single j 1 : Fin (m + 1) → ℤ) k : ℤ) : ℝ) =
      s i - s j := by
    simp only [Pi.sub_apply, Int.cast_sub, mul_sub, Finset.sum_sub_distrib, Pi.single_apply,
      Int.cast_ite, Int.cast_one, Int.cast_zero, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [← Units.val_lt_val, Units.val_one, rootValue, Units.val_mul, Units.val_zpow_eq_zpow_val,
    residueUnit_val, ← NNReal.coe_lt_coe, NNReal.coe_mul, NNReal.coe_zpow, coe_character, hsum,
    NNReal.coe_one, residueCardinality_eq_absNorm, ← Real.rpow_intCast, ← Real.rpow_add hq]
  refine Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast one_lt_absNorm v) ?_
  have := hs i j hij hw
  push_cast
  linarith

/-! ### Convergence of the intertwining integral -/

/-- The `p`-adic Gindikin–Karpelevich convergence: the finite weight of `w⁻¹ a`, for `a` in
`U ∩ w U⁻ w⁻¹` in its inversion coordinates, is integrable for every additive Haar measure. -/
theorem integrable_finiteWeight {m : ℕ} (v : FinitePlace F) (μ : Measure (FiniteCompletion F v))
    [μ.IsAddHaarMeasure] {s : Fin (m + 1) → ℝ} {w : Equiv.Perm (Fin (m + 1))}
    (hs : ∀ i j : Fin (m + 1), i < j → w j < w i → ((j : ℕ) : ℝ) - (i : ℕ) < s i - s j) :
    Integrable (fun X : InversionRoot w → FiniteCompletion F v =>
      ((finiteWeight v s ((permutation (m + 1) (FiniteCompletion F v) w)⁻¹ *
        ((inversionCoordinates w).symm X).val) : ℝ) : ℂ)) (Measure.pi fun _ => μ) := by
  set hπ := ord_uniformizer v
  set χ := character v s
  have hlt := intertwining_spherical_lt_top hπ μ w (rootCondition v hs) 1
  simp only [intertwining, mul_one] at hlt
  have hcont : Continuous fun X : InversionRoot w → FiniteCompletion F v =>
      spherical hπ χ ((permutation (m + 1) (FiniteCompletion F v) w)⁻¹ *
        ((inversionCoordinates w).symm X).val) := by
    simpa only [mul_one] using
      continuous_intertwining_integrand (w := w) (continuous_spherical hπ χ) 1
  refine ⟨(Complex.continuous_ofReal.comp (ENNReal.continuousOn_toReal.comp_continuous hcont
    fun X => spherical_ne_top hπ χ _)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  refine lt_of_eq_of_lt (lintegral_congr fun X => ?_) hlt
  rw [← ofReal_norm, Complex.norm_real, ofReal_norm, finiteWeight,
    Real.enorm_eq_ofReal ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (spherical_ne_top hπ χ _)]

end Langlands.Global.FiniteCompletionSphericalWeight
