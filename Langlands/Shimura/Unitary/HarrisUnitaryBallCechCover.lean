import Langlands.Analysis.CechGroupCohomology
import Langlands.Analysis.ConvexCoverCechStatement
import Langlands.Shimura.Unitary.HarrisUnitaryBallCutoff

/-! # A convex equivariant cover of the negative-line ball

Let `Δ` be a discrete subgroup of the norm-one group `G` with compact left quotient, acting on
the negative-line ball `{z ∈ ℂ^r | ∑ |zᵢ|² < 1}` by fractional linear maps. For `0 < τ < 1`
the translates `γ · {x | ∑ |xᵢ|² < τ}`, `γ ∈ Δ`, are the sets
`{z | ∑ |zᵢ|² + (1 - τ) |ℓ_γ(z)|² < 1}`, where `ℓ_γ(z)` is the last homogeneous coordinate of
`γ⁻¹ · [z : 1]` (`mem_harrisBallCechCover_iff`). They are open and Euclidean-convex, their
nerve is stable under left translation of the indices, and only finitely many of them meet
the set indexed by `1` (proper discontinuity). If `τ` is chosen so that `{x | ∑ |xᵢ|² < τ}`
meets every orbit, the sets cover the ball, which is convex. Given exactness of the ordered
Čech complex of such covers (`ConvexCoverCechExactStatement`), the group cohomology of `Δ`
with coefficients in a finite-dimensional complex representation is finite-dimensional
(`finite_groupCohomology_harrisBall`). See `HarrisUnitaryBallCechCover.md`. -/

noncomputable section

open Matrix Set

set_option autoImplicit false

namespace Langlands.Shimura

open Langlands.Analysis Langlands.QuotientIntegration

variable {r : ℕ} {I : Type} [Fintype I] [DecidableEq I] {d : I}

local notation "V" => (Fin r → ℂ)
local notation "N" => (Fin (r + 1) → ℂ)
local notation "G" => HarrisUnitaryGroup (r + 1) I d
local notation "J" => signatureMatrix (r + 1) r
local notation "X" => HarrisNegativeBall r

/-! ## The squared norm and the last homogeneous coordinate -/

/-- The squared Euclidean norm `∑ᵢ |zᵢ|²` on `ℂ^r`. -/
def harrisBallNormSq (z : Fin r → ℂ) : ℝ :=
  ∑ i, Complex.normSq (z i)

theorem harrisBallNormSq_nonneg (z : V) : 0 ≤ harrisBallNormSq z :=
  Finset.sum_nonneg fun i _ => Complex.normSq_nonneg (z i)

theorem continuous_harrisBallNormSq : Continuous (harrisBallNormSq : V → ℝ) :=
  continuous_finsetSum _ fun i _ => Complex.continuous_normSq.comp (continuous_apply i)

/-- The last homogeneous coordinate of `g · [z : 1]`: the last entry of the distinguished
matrix of `g` applied to the column `(z, 1)`. -/
def harrisBallDenominator (g : G) (z : V) : ℂ :=
  (harrisUnitaryMatrix g d *ᵥ (Fin.snoc z 1 : N)) (Fin.last r)

omit [Fintype I] in
theorem harrisBallDenominator_eq (g : G) (z : V) :
    harrisBallDenominator g z =
      ∑ j : Fin r, harrisUnitaryMatrix g d (Fin.last r) j.castSucc * z j +
        harrisUnitaryMatrix g d (Fin.last r) (Fin.last r) := by
  simp [harrisBallDenominator, mulVec, dotProduct, Fin.sum_univ_castSucc]

omit [Fintype I] in
theorem continuous_harrisBallDenominator (g : G) : Continuous (harrisBallDenominator g) := by
  have h : harrisBallDenominator g = fun z : V =>
      ∑ j : Fin r, harrisUnitaryMatrix g d (Fin.last r) j.castSucc * z j +
        harrisUnitaryMatrix g d (Fin.last r) (Fin.last r) :=
    funext (harrisBallDenominator_eq g)
  rw [h]
  exact (continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j)).add
    continuous_const

omit [Fintype I] in
/-- The last homogeneous coordinate is affine in `z`. -/
theorem harrisBallDenominator_combo (g : G) (x y : V) {a b : ℝ} (hab : a + b = 1) :
    harrisBallDenominator g (a • x + b • y) =
      (a : ℂ) * harrisBallDenominator g x + (b : ℂ) * harrisBallDenominator g y := by
  rw [harrisBallDenominator_eq, harrisBallDenominator_eq, harrisBallDenominator_eq]
  have hab' : (a : ℂ) + b = 1 := by exact_mod_cast hab
  have h1 : ∑ j : Fin r, harrisUnitaryMatrix g d (Fin.last r) j.castSucc * (a • x + b • y) j =
      (a : ℂ) * ∑ j : Fin r, harrisUnitaryMatrix g d (Fin.last r) j.castSucc * x j +
        (b : ℂ) * ∑ j : Fin r, harrisUnitaryMatrix g d (Fin.last r) j.castSucc * y j := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.add_apply, Pi.smul_apply, Complex.real_smul]
    ring
  rw [h1]
  linear_combination (-(harrisUnitaryMatrix g d (Fin.last r) (Fin.last r))) * hab'

/-! ## The Hermitian form and the action on the ball -/

private theorem star_dotProduct_signature (x : N) :
    star x ⬝ᵥ (J *ᵥ x) =
      ((∑ i : Fin r, Complex.normSq (x i.castSucc) - Complex.normSq (x (Fin.last r)) : ℝ) : ℂ) := by
  simp only [signatureMatrix, dotProduct, mulVec_diagonal, Pi.star_apply]
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.is_lt, ite_true, Fin.val_last, lt_irrefl, ite_false, one_mul,
    neg_one_mul, mul_neg]
  have hn : ∀ z : ℂ, star z * z = (Complex.normSq z : ℂ) :=
    fun z => (mul_comm _ _).trans (Complex.mul_conj z)
  simp only [hn]
  push_cast
  ring

omit [Fintype I] in
private theorem star_dotProduct_signature_mulVec (g : G) (x : N) :
    star (harrisUnitaryMatrix g d *ᵥ x) ⬝ᵥ (J *ᵥ (harrisUnitaryMatrix g d *ᵥ x)) =
      star x ⬝ᵥ (J *ᵥ x) := by
  simp only [star_mulVec, mulVec_mulVec, dotProduct_mulVec, vecMul_vecMul,
    ← star_eq_conjTranspose, ← Matrix.mul_assoc, harrisUnitaryMatrix_preserves_signature]

omit [Fintype I] in
/-- The Hermitian form of signature `(r, 1)` is preserved: for `y = g (z, 1)`,
`∑ᵢ |yᵢ|² - |y_last|² = ∑ᵢ |zᵢ|² - 1`. -/
theorem harrisBall_sum_normSq (g : G) (z : V) :
    ∑ i : Fin r, Complex.normSq ((harrisUnitaryMatrix g d *ᵥ (Fin.snoc z 1 : N)) i.castSucc) =
      harrisBallNormSq z - 1 + Complex.normSq (harrisBallDenominator g z) := by
  have h := star_dotProduct_signature_mulVec g (Fin.snoc z 1 : N)
  rw [star_dotProduct_signature, star_dotProduct_signature] at h
  have h' := Complex.ofReal_injective h
  simp only [Fin.snoc_castSucc, Fin.snoc_last, Complex.normSq_one] at h'
  unfold harrisBallNormSq harrisBallDenominator
  linarith

omit [Fintype I] in
theorem harrisBallDenominator_ne_zero (g : G) {z : V} (hz : harrisBallNormSq z < 1) :
    harrisBallDenominator g z ≠ 0 := by
  intro h0
  have h := harrisBall_sum_normSq g z
  rw [h0, Complex.normSq_zero] at h
  have hs : 0 ≤ ∑ i : Fin r,
      Complex.normSq ((harrisUnitaryMatrix g d *ᵥ (Fin.snoc z 1 : N)) i.castSucc) :=
    Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _
  linarith

omit [Fintype I] in
theorem harrisBall_smul_val_apply (g : G) (x : X) (i : Fin r) :
    (g • x).val i = (harrisUnitaryMatrix g d *ᵥ (Fin.snoc x.val 1 : N)) i.castSucc /
      harrisBallDenominator g x.val :=
  rfl

omit [Fintype I] in
theorem harrisBallNormSq_smul (g : G) (x : X) :
    harrisBallNormSq (g • x).val =
      (harrisBallNormSq x.val - 1 + Complex.normSq (harrisBallDenominator g x.val)) /
        Complex.normSq (harrisBallDenominator g x.val) := by
  have h : harrisBallNormSq (g • x).val = ∑ i : Fin r,
      Complex.normSq ((harrisUnitaryMatrix g d *ᵥ (Fin.snoc x.val 1 : N)) i.castSucc) /
        Complex.normSq (harrisBallDenominator g x.val) := by
    simp only [harrisBallNormSq, harrisBall_smul_val_apply, Complex.normSq_div]
  rw [h, ← Finset.sum_div, harrisBall_sum_normSq]

omit [Fintype I] in
/-- `g · x` lies in `{|·|² < τ}` exactly when `|x|² + (1 - τ) |ℓ_g(x)|² < 1`. -/
theorem harrisBallNormSq_smul_lt_iff (g : G) (x : X) (τ : ℝ) :
    harrisBallNormSq (g • x).val < τ ↔
      harrisBallNormSq x.val + (1 - τ) * Complex.normSq (harrisBallDenominator g x.val) < 1 := by
  have hD : 0 < Complex.normSq (harrisBallDenominator g x.val) :=
    Complex.normSq_pos.mpr (harrisBallDenominator_ne_zero g x.property)
  rw [harrisBallNormSq_smul, div_lt_iff₀ hD, sub_mul, one_mul]
  constructor <;> intro h <;> linarith

/-! ## The cover -/

private theorem normSq_combo_le (u v : ℂ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    Complex.normSq ((a : ℂ) * u + (b : ℂ) * v) ≤ a * Complex.normSq u + b * Complex.normSq v := by
  have hb' : b = 1 - a := by linarith
  subst hb'
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (u.re - v.re)),
    mul_nonneg (mul_nonneg ha hb) (sq_nonneg (u.im - v.im))]

private theorem harrisBallNormSq_combo_le (x y : V) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) :
    harrisBallNormSq (a • x + b • y) ≤ a * harrisBallNormSq x + b * harrisBallNormSq y := by
  unfold harrisBallNormSq
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have h := normSq_combo_le (x i) (y i) ha hb hab
  simpa only [Pi.add_apply, Pi.smul_apply, Complex.real_smul] using h

variable (Δ : Subgroup (HarrisUnitaryGroup (r + 1) I d))

/-- The translates `γ · {x | ∑ |xᵢ|² < τ}`, `γ ∈ Δ`, as subsets of `ℂ^r`: the points `z` with
`∑ |zᵢ|² + (1 - τ) |ℓ(z)|² < 1`, where `ℓ(z)` is the last homogeneous coordinate of
`γ⁻¹ · [z : 1]`. -/
def harrisBallCechCover (τ : ℝ) (γ : Δ) : Set (Fin r → ℂ) :=
  {z | harrisBallNormSq z +
    (1 - τ) * Complex.normSq (harrisBallDenominator ((γ : G)⁻¹) z) < 1}

omit [Fintype I] in
theorem mem_harrisBallCechCover_iff (τ : ℝ) (γ : Δ) (x : X) :
    x.val ∈ harrisBallCechCover Δ τ γ ↔ harrisBallNormSq (γ⁻¹ • x).val < τ := by
  rw [Subgroup.smul_def, Subgroup.coe_inv, harrisBallNormSq_smul_lt_iff]
  rfl

omit [Fintype I] in
theorem harrisBallCechCover_subset {τ : ℝ} (hτ : τ ≤ 1) (γ : Δ) :
    harrisBallCechCover Δ τ γ ⊆ harrisNegativeBallSet r := by
  intro z hz
  have h : 0 ≤ (1 - τ) * Complex.normSq (harrisBallDenominator ((γ : G)⁻¹) z) :=
    mul_nonneg (by linarith) (Complex.normSq_nonneg _)
  change harrisBallNormSq z < 1
  exact lt_of_le_of_lt (le_add_of_nonneg_right h) hz

omit [Fintype I] in
theorem isOpen_harrisBallCechCover (τ : ℝ) (γ : Δ) : IsOpen (harrisBallCechCover Δ τ γ) :=
  isOpen_lt (continuous_harrisBallNormSq.add (continuous_const.mul
    (Complex.continuous_normSq.comp (continuous_harrisBallDenominator _)))) continuous_const

omit [Fintype I] in
theorem convex_harrisBallCechCover {τ : ℝ} (hτ : τ ≤ 1) (γ : Δ) :
    Convex ℝ (harrisBallCechCover Δ τ γ) := by
  refine convex_iff_forall_pos.mpr fun x hx y hy a b ha hb hab => ?_
  change harrisBallNormSq x + (1 - τ) *
    Complex.normSq (harrisBallDenominator ((γ : G)⁻¹) x) < 1 at hx
  change harrisBallNormSq y + (1 - τ) *
    Complex.normSq (harrisBallDenominator ((γ : G)⁻¹) y) < 1 at hy
  change harrisBallNormSq (a • x + b • y) + (1 - τ) *
    Complex.normSq (harrisBallDenominator ((γ : G)⁻¹) (a • x + b • y)) < 1
  have hN := harrisBallNormSq_combo_le x y ha.le hb.le hab
  have hD := normSq_combo_le (harrisBallDenominator ((γ : G)⁻¹) x)
    (harrisBallDenominator ((γ : G)⁻¹) y) ha.le hb.le hab
  rw [← harrisBallDenominator_combo _ x y hab] at hD
  have hD' := mul_le_mul_of_nonneg_left hD (show 0 ≤ 1 - τ by linarith)
  have hx' := mul_lt_mul_of_pos_left hx ha
  have hy' := mul_lt_mul_of_pos_left hy hb
  nlinarith

omit [Fintype I] in
theorem iUnion_harrisBallCechCover {τ : ℝ} (hτ : τ ≤ 1)
    (hcov : ∀ x : X, ∃ γ : Δ, harrisBallNormSq (γ • x).val < τ) :
    ⋃ γ, harrisBallCechCover Δ τ γ = harrisNegativeBallSet r := by
  apply Subset.antisymm (iUnion_subset fun γ => harrisBallCechCover_subset Δ hτ γ)
  intro z hz
  obtain ⟨γ, hγ⟩ := hcov ⟨z, hz⟩
  refine mem_iUnion.2 ⟨γ⁻¹, ?_⟩
  rw [show z = (⟨z, hz⟩ : X).val from rfl, mem_harrisBallCechCover_iff, inv_inv]
  exact hγ

omit [Fintype I] in
theorem isCechTranslationInvariant_harrisBallCechCover {τ : ℝ} (hτ : τ ≤ 1) :
    IsCechTranslationInvariant (harrisBallCechCover Δ τ) := by
  rintro g p σ ⟨z, hz⟩
  have hz1 : z ∈ harrisNegativeBallSet r :=
    harrisBallCechCover_subset Δ hτ (σ 0) (mem_iInter.1 hz 0)
  let x : X := ⟨z, hz1⟩
  refine ⟨(g • x).val, mem_iInter.2 fun i => ?_⟩
  rw [mem_harrisBallCechCover_iff, _root_.mul_inv_rev, mul_smul, inv_smul_smul]
  exact (mem_harrisBallCechCover_iff Δ τ (σ i) x).1 (mem_iInter.1 hz i)

omit [Fintype I] in
theorem nonempty_harrisBallCechCover_one {τ : ℝ} (hτ : 0 < τ) :
    (harrisBallCechCover Δ τ 1).Nonempty := by
  refine ⟨(harrisBallOrigin r).val, ?_⟩
  rw [mem_harrisBallCechCover_iff, inv_one, one_smul]
  have h0 : harrisBallNormSq (harrisBallOrigin r).val = 0 := by
    simp [harrisBallNormSq, harrisBallOrigin]
  rw [h0]
  exact hτ

private theorem isCompact_harrisBall_normSq_le {τ : ℝ} (hτ : τ < 1) :
    IsCompact {x : X | harrisBallNormSq x.val ≤ τ} := by
  have hK : IsCompact {z : V | harrisBallNormSq z ≤ τ} := by
    apply Metric.isCompact_of_isClosed_isBounded
    · exact isClosed_le continuous_harrisBallNormSq continuous_const
    · rw [isBounded_iff_forall_norm_le]
      refine ⟨1, fun z hz => ?_⟩
      refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
      have hi : Complex.normSq (z i) ≤ harrisBallNormSq z :=
        Finset.single_le_sum (fun j _ => Complex.normSq_nonneg (z j)) (Finset.mem_univ i)
      have hz' : harrisBallNormSq z ≤ τ := hz
      rw [Complex.normSq_eq_norm_sq] at hi
      nlinarith [norm_nonneg (z i)]
  rw [Subtype.isCompact_iff]
  convert hK using 1
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hx
  · intro hz
    exact ⟨⟨z, lt_of_le_of_lt hz hτ⟩, hz, rfl⟩

theorem finite_harrisBallCechCover [DiscreteTopology Δ] {τ : ℝ} (hτ : τ < 1) :
    {γ : Δ | (harrisBallCechCover Δ τ 1 ∩ harrisBallCechCover Δ τ γ).Nonempty}.Finite := by
  have := properlyDiscontinuousSMul_harrisBall Δ
  have hK := isCompact_harrisBall_normSq_le (r := r) hτ
  refine (ProperlyDiscontinuousSMul.finite_disjoint_inter_image hK hK).subset ?_
  rintro γ ⟨z, hz1, hzγ⟩
  let x : X := ⟨z, harrisBallCechCover_subset Δ hτ.le 1 hz1⟩
  have h1 := (mem_harrisBallCechCover_iff Δ τ 1 x).1 hz1
  have h2 := (mem_harrisBallCechCover_iff Δ τ γ x).1 hzγ
  rw [inv_one, one_smul] at h1
  have hne : ((fun y : X => γ • y) '' {y : X | harrisBallNormSq y.val ≤ τ} ∩
      {y : X | harrisBallNormSq y.val ≤ τ}).Nonempty :=
    ⟨x, ⟨γ⁻¹ • x, h2.le, smul_inv_smul γ x⟩, h1.le⟩
  exact hne

/-- A radius `τ ∈ (0, 1)` such that `{x | ∑ |xᵢ|² < τ}` meets every `Δ`-orbit of the ball. -/
theorem exists_harrisBall_radius [DiscreteTopology Δ] [CompactSpace (LeftQuotient Δ)] :
    ∃ τ : ℝ, 0 < τ ∧ τ < 1 ∧ ∀ x : X, ∃ γ : Δ, harrisBallNormSq (γ • x).val < τ := by
  obtain ⟨C, hC, hcov⟩ := exists_isCompact_harrisBall_orbit_cover Δ
  have hcont : Continuous fun x : X => harrisBallNormSq x.val :=
    continuous_harrisBallNormSq.comp continuous_subtype_val
  rcases C.eq_empty_or_nonempty with hCe | hCne
  · refine ⟨1 / 2, by norm_num, by norm_num, fun x => ?_⟩
    obtain ⟨γ, hγ⟩ := hcov x
    rw [hCe] at hγ
    exact absurd hγ (Set.notMem_empty _)
  · obtain ⟨x₀, _, hmax⟩ := hC.exists_isMaxOn hCne hcont.continuousOn
    have h0 : harrisBallNormSq x₀.val < 1 := x₀.property
    have h0' := harrisBallNormSq_nonneg x₀.val
    refine ⟨(harrisBallNormSq x₀.val + 1) / 2, by linarith, by linarith, fun x => ?_⟩
    obtain ⟨γ, hγ⟩ := hcov x
    have hle := isMaxOn_iff.mp hmax _ hγ
    change harrisBallNormSq (γ • x).val ≤ harrisBallNormSq x₀.val at hle
    exact ⟨γ, by linarith⟩

/-- Finite-dimensionality of the group cohomology of a discrete cocompact subgroup of the
norm-one group, given exactness of the ordered Čech complex of convex open covers with convex
union: `H^q(Δ; W)` is finite-dimensional for every finite-dimensional complex representation
`W` of `Δ`. -/
theorem finite_groupCohomology_harrisBall (hcech : ConvexCoverCechExactStatement.{0, 0, 0})
    [DiscreteTopology Δ] [CompactSpace (LeftQuotient Δ)] {W : Type} [AddCommGroup W]
    [Module ℂ W] [Module.Finite ℂ W] (ρ : Representation ℂ Δ W) (q : ℕ) :
    Module.Finite ℂ (groupCohomology (Rep.of ρ) q) := by
  obtain ⟨τ, hτ0, hτ1, hcov⟩ := exists_harrisBall_radius Δ
  have hunion : Convex ℝ (⋃ γ, harrisBallCechCover Δ τ γ) := by
    rw [iUnion_harrisBallCechCover Δ hτ1.le hcov]
    exact convex_harrisNegativeBallSet r
  have hexact := hcech V Δ (harrisBallCechCover Δ τ) (isOpen_harrisBallCechCover Δ τ)
    (convex_harrisBallCechCover Δ hτ1.le) hunion W
  exact finite_groupCohomology_of_cechCover
    (isCechTranslationInvariant_harrisBallCechCover Δ hτ1.le) ℂ ρ
    (nonempty_harrisBallCechCover_one Δ hτ0) (finite_harrisBallCechCover Δ hτ1)
    hexact.1 hexact.2 q

end Langlands.Shimura
