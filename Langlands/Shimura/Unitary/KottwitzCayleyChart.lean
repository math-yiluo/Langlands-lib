import Langlands.Shimura.Unitary.KottwitzCayleyGroupLaw
import Langlands.HarmonicAnalysis.UltrametricChartVolume

/-! # Cayley coordinates as an ultrametric group chart

Let `A` be finite-dimensional over `ℚ`. Over a complete ultrametric nontrivially normed field `F`
that is a `ℚ`-algebra (so of characteristic zero), let `x` be a point of the
similitude group whose centralizer subalgebra in `F ⊗[ℚ] A` is commutative, and let `b` be a
basis of the tangent space of the ordinary centralizer of `x`. The relation "`g` is the Cayley
point of `∑ i, a i • b i`" between coordinates `a : Fin d → F` and points `g` of the centralizer
is then an ultrametric group chart on a small ball (`IsUltrametricGroupChart`): small coordinates
have Cayley points, distinct small coordinates have distinct points, and products and quotients
of points deviate from sums and differences of coordinates quadratically.

The estimates use the submultiplicative norm on `F ⊗[ℚ] A` induced by left multiplication
matrices in a basis, with the `ℓ^∞` operator norm on matrices. This norm is only a tool of the
proofs: the main statement `exists_isUltrametricGroupChart_cayley` does not mention it.
-/

noncomputable section

open NumberField
open scoped TensorProduct

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Langlands.Shimura.KottwitzLocal

open TraceFormula Langlands.HarmonicAnalysis

variable {E : Type*} {K : Type*} {A : Type*}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
variable {σ : SecondKindInvolution E K A}

section Linear

variable {S : Type*} [Field S] [Algebra ℚ S] [CharZero S]

local notation "ρ" => σ.rationalInvolution.baseChange S

theorem cayleyT_sub (z z' : (S ⊗[ℚ] A) × S) : cayleyT z' - cayleyT z = cayleyT (z' - z) := by
  simp only [cayleyT, Prod.fst_sub, Prod.snd_sub, sub_div, map_sub, smul_sub]
  abel

theorem cayleyS_sub (z z' : (S ⊗[ℚ] A) × S) : cayleyS z' - cayleyS z = (z' - z).2 / 2 := by
  simp only [cayleyS, Prod.snd_sub, sub_div]
  ring

theorem cayleyS_sub_one (z : (S ⊗[ℚ] A) × S) : cayleyS z - 1 = z.2 / 2 := by
  simp only [cayleyS, add_sub_cancel_left]

/-- The difference of three vectors in Cayley form. -/
theorem ofCayley_sub_sub (τ τ₁ τ₂ : S ⊗[ℚ] A) (c c₁ c₂ : S) :
    ofCayley τ c - ofCayley τ₁ c₁ - ofCayley τ₂ c₂ =
      ((2 : S) • (τ - τ₁ - τ₂) + algebraMap S (S ⊗[ℚ] A) (c - c₁ - c₂ + 1),
        2 * (c - c₁ - c₂ + 1)) := by
  refine Prod.ext ?_ ?_
  · simp only [ofCayley, Prod.fst_sub, smul_sub, map_sub, map_add, map_one]
    abel
  · simp only [ofCayley, Prod.snd_sub]
    ring

/-- The alternating sum of three vectors in Cayley form. -/
theorem ofCayley_sub_add (τ τ₁ τ₂ : S ⊗[ℚ] A) (c c₁ c₂ : S) :
    ofCayley τ c - ofCayley τ₁ c₁ + ofCayley τ₂ c₂ =
      ((2 : S) • (τ - τ₁ + τ₂) + algebraMap S (S ⊗[ℚ] A) (c - c₁ + c₂ - 1),
        2 * (c - c₁ + c₂ - 1)) := by
  refine Prod.ext ?_ ?_
  · simp only [ofCayley, Prod.fst_add, Prod.fst_sub, smul_sub, smul_add, map_sub, map_add,
      map_one]
    abel
  · simp only [ofCayley, Prod.snd_add, Prod.snd_sub]
    ring

omit [CharZero S] in
theorem isCentralizerTangent_id_iff (x : σ.rationalInvolution.Points S) (z : (S ⊗[ℚ] A) × S) :
    IsCentralizerTangent (AlgHom.id ℚ S) x z ↔
      z.1 + ρ z.1 = algebraMap S (S ⊗[ℚ] A) z.2 ∧ (x.1.1 : S ⊗[ℚ] A) * z.1 = z.1 * x.1.1 := by
  simp only [IsCentralizerTangent, AlgebraInvolution.changeCoefficients_id, AlgHom.id_apply,
    and_true]

omit [CharZero S] in
/-- The tangent space of the ordinary centralizer is closed under linear combinations. -/
theorem isCentralizerTangent_id_sum {x : σ.rationalInvolution.Points S} {ι : Type*}
    (s : Finset ι) {b : ι → (S ⊗[ℚ] A) × S}
    (hb : ∀ i, IsCentralizerTangent (AlgHom.id ℚ S) x (b i)) (a : ι → S) :
    IsCentralizerTangent (AlgHom.id ℚ S) x (∑ i ∈ s, a i • b i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, isCentralizerTangent_id_iff]
    simp only [Prod.fst_zero, Prod.snd_zero, add_zero, map_zero,
      mul_zero, zero_mul, and_self]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    rw [isCentralizerTangent_id_iff] at ih ⊢
    obtain ⟨h1, h2⟩ := (isCentralizerTangent_id_iff x (b i)).mp (hb i)
    obtain ⟨ih1, ih2⟩ := ih
    refine ⟨?_, ?_⟩
    · simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        AlgebraInvolution.apply_smul, map_add, smul_eq_mul,
        map_mul, ← ih1, ← Algebra.smul_def]
      rw [← h1, smul_add]
      abel
    · simp only [Prod.fst_add, Prod.smul_fst, mul_add, add_mul, mul_smul_comm, smul_mul_assoc,
        h2, ih2]

end Linear

section Estimates

variable [Module.Finite ℚ A]
variable {F : Type*} [NontriviallyNormedField F] [Algebra ℚ F] [CharZero F]

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

open Classical in
variable (F A) in
/-- The submultiplicative norm on `F ⊗[ℚ] A` given by the `ℓ^∞` operator norm of left
multiplication matrices in the scalar extension of a chosen `ℚ`-basis of `A`. Used as a local
instance in the estimates below. -/
abbrev tensorNormedRing : NormedRing (F ⊗[ℚ] A) :=
  NormedRing.induced (F ⊗[ℚ] A) (Matrix (Module.Free.ChooseBasisIndex ℚ A)
    (Module.Free.ChooseBasisIndex ℚ A) F)
    (Algebra.leftMulMatrix (Algebra.TensorProduct.basis F (Module.Free.chooseBasis ℚ A)))
    (Algebra.leftMulMatrix_injective _)

attribute [local instance] tensorNormedRing

open Classical in
variable (F A) in
/-- The normed `F`-algebra structure belonging to `tensorNormedRing`. -/
abbrev tensorNormedAlgebra : NormedAlgebra F (F ⊗[ℚ] A) :=
  NormedAlgebra.induced F (F ⊗[ℚ] A) (Matrix (Module.Free.ChooseBasisIndex ℚ A)
    (Module.Free.ChooseBasisIndex ℚ A) F)
    (Algebra.leftMulMatrix (Algebra.TensorProduct.basis F (Module.Free.chooseBasis ℚ A)))

attribute [local instance] tensorNormedAlgebra

variable (F A) in
/-- The constant in the linear bound for the Cayley coordinates. -/
private def kappa : ℝ := ‖(2 : F)⁻¹‖ * (1 + ‖(2 : F)⁻¹‖ * ‖(1 : F ⊗[ℚ] A)‖)

variable (F A) in
/-- The constant in the quadratic bound for the deviation of the group law. -/
private def devConst : ℝ :=
  (‖(2 : F)‖ + ‖(1 : F ⊗[ℚ] A)‖) * kappa A F ^ 2 * (2 * ‖(1 : F ⊗[ℚ] A)‖ + 2)

private theorem kappa_nonneg : 0 ≤ kappa A F := by
  unfold kappa
  positivity

private theorem norm_two_inv_le_kappa : ‖(2 : F)⁻¹‖ ≤ kappa A F := by
  unfold kappa
  have h0 : 0 ≤ ‖(2 : F)⁻¹‖ * ‖(1 : F ⊗[ℚ] A)‖ := by positivity
  calc ‖(2 : F)⁻¹‖ = ‖(2 : F)⁻¹‖ * 1 := (mul_one _).symm
    _ ≤ _ := by gcongr; linarith

private theorem devConst_nonneg : 0 ≤ devConst A F := by
  unfold devConst
  have := kappa_nonneg (F := F) (A := A)
  positivity

private theorem norm_cayleyT_le (z : (F ⊗[ℚ] A) × F) : ‖cayleyT z‖ ≤ kappa A F * ‖z‖ := by
  have h1 : ‖z.1‖ ≤ ‖z‖ := norm_fst_le z
  have h2 : ‖z.2‖ ≤ ‖z‖ := norm_snd_le z
  have hA : ‖algebraMap F (F ⊗[ℚ] A) (z.2 / 2)‖ ≤ ‖(2 : F)⁻¹‖ * ‖(1 : F ⊗[ℚ] A)‖ * ‖z‖ := by
    rw [norm_algebraMap, div_eq_mul_inv, norm_mul]
    calc ‖z.2‖ * ‖(2 : F)⁻¹‖ * ‖(1 : F ⊗[ℚ] A)‖
        = (‖(2 : F)⁻¹‖ * ‖(1 : F ⊗[ℚ] A)‖) * ‖z.2‖ := by ring
      _ ≤ (‖(2 : F)⁻¹‖ * ‖(1 : F ⊗[ℚ] A)‖) * ‖z‖ := by gcongr
  calc ‖cayleyT z‖ = ‖(2 : F)⁻¹ • (z.1 - algebraMap F (F ⊗[ℚ] A) (z.2 / 2))‖ := rfl
    _ ≤ ‖(2 : F)⁻¹‖ * ‖z.1 - algebraMap F (F ⊗[ℚ] A) (z.2 / 2)‖ := norm_smul_le _ _
    _ ≤ ‖(2 : F)⁻¹‖ * (‖z.1‖ + ‖algebraMap F (F ⊗[ℚ] A) (z.2 / 2)‖) := by
        gcongr
        exact norm_sub_le _ _
    _ ≤ ‖(2 : F)⁻¹‖ * (‖z‖ + ‖(2 : F)⁻¹‖ * ‖(1 : F ⊗[ℚ] A)‖ * ‖z‖) := by gcongr
    _ = kappa A F * ‖z‖ := by unfold kappa; ring

private theorem norm_cayleyS_sub_one_le (z : (F ⊗[ℚ] A) × F) :
    ‖cayleyS z - 1‖ ≤ kappa A F * ‖z‖ := by
  rw [cayleyS_sub_one, div_eq_mul_inv, norm_mul]
  calc ‖z.2‖ * ‖(2 : F)⁻¹‖ ≤ ‖z‖ * kappa A F := by
        gcongr
        · exact norm_snd_le z
        · exact norm_two_inv_le_kappa
    _ = kappa A F * ‖z‖ := mul_comm _ _

private theorem norm_cayleyS_sub_le (z z' : (F ⊗[ℚ] A) × F) :
    ‖cayleyS z' - cayleyS z‖ ≤ kappa A F * ‖z' - z‖ := by
  rw [cayleyS_sub, div_eq_mul_inv, norm_mul]
  calc ‖(z' - z).2‖ * ‖(2 : F)⁻¹‖ ≤ ‖z' - z‖ * kappa A F := by
        gcongr
        · exact norm_snd_le _
        · exact norm_two_inv_le_kappa
    _ = kappa A F * ‖z' - z‖ := mul_comm _ _

private theorem norm_pair_le (τ : F ⊗[ℚ] A) (c : F) :
    ‖((2 : F) • τ + algebraMap F (F ⊗[ℚ] A) c, 2 * c)‖ ≤
      (‖(2 : F)‖ + ‖(1 : F ⊗[ℚ] A)‖) * (‖τ‖ + ‖c‖) := by
  have h2 := norm_nonneg (2 : F)
  have h1 := norm_nonneg (1 : F ⊗[ℚ] A)
  have hτ := norm_nonneg τ
  have hc := norm_nonneg c
  rw [Prod.norm_mk]
  refine max_le ?_ ?_
  · calc ‖(2 : F) • τ + algebraMap F (F ⊗[ℚ] A) c‖
        ≤ ‖(2 : F) • τ‖ + ‖algebraMap F (F ⊗[ℚ] A) c‖ := norm_add_le _ _
      _ = ‖(2 : F)‖ * ‖τ‖ + ‖c‖ * ‖(1 : F ⊗[ℚ] A)‖ := by rw [norm_smul, norm_algebraMap]
      _ ≤ _ := by nlinarith
  · rw [norm_mul]
    nlinarith

/-- A two-sided bound for an inverse of `1 + w` with `‖w‖ ≤ 1/4`. -/
private theorem norm_inv_le {w u : F ⊗[ℚ] A} (hw : ‖w‖ ≤ 1 / 4) (hu : u * (1 + w) = 1) :
    ‖u‖ ≤ 2 * ‖(1 : F ⊗[ℚ] A)‖ := by
  have e : u = 1 - u * w := by
    rw [mul_add, mul_one] at hu
    rw [← hu]
    abel
  have hb : ‖u‖ ≤ ‖(1 : F ⊗[ℚ] A)‖ + ‖u‖ * ‖w‖ := by
    calc ‖u‖ = ‖1 - u * w‖ := by rw [← e]
      _ ≤ ‖(1 : F ⊗[ℚ] A)‖ + ‖u * w‖ := norm_sub_le _ _
      _ ≤ ‖(1 : F ⊗[ℚ] A)‖ + ‖u‖ * ‖w‖ := by gcongr; exact norm_mul_le _ _
  have hq : ‖u‖ * ‖w‖ ≤ ‖u‖ * (1 / 4) := by gcongr
  have := norm_nonneg u
  have := norm_nonneg (1 : F ⊗[ℚ] A)
  linarith

/-- **Quadratic deviation of the product.** If `κ‖z‖ ≤ 1/2`, `κ‖z'‖ ≤ 1/2` and
`u (1 + t t') = 1`, the vector `ofCayley ((t + t') u) (s s')` differs from `z + z'` by at most
`K ‖z‖ ‖z'‖`. -/
private theorem norm_mul_dev_le (z z' : (F ⊗[ℚ] A) × F) (hz : kappa A F * ‖z‖ ≤ 1 / 2)
    (hz' : kappa A F * ‖z'‖ ≤ 1 / 2) {u : F ⊗[ℚ] A}
    (hu : u * (1 + cayleyT z * cayleyT z') = 1) :
    ‖ofCayley ((cayleyT z + cayleyT z') * u) (cayleyS z * cayleyS z') - z - z'‖ ≤
      devConst A F * ‖z‖ * ‖z'‖ := by
  set t := cayleyT z with ht_def
  set t' := cayleyT z' with ht'_def
  set s := cayleyS z with hs_def
  set s' := cayleyS z' with hs'_def
  have hκ := kappa_nonneg (F := F) (A := A)
  have ht : ‖t‖ ≤ kappa A F * ‖z‖ := norm_cayleyT_le z
  have ht' : ‖t'‖ ≤ kappa A F * ‖z'‖ := norm_cayleyT_le z'
  have hs : ‖s - 1‖ ≤ kappa A F * ‖z‖ := norm_cayleyS_sub_one_le z
  have hs' : ‖s' - 1‖ ≤ kappa A F * ‖z'‖ := norm_cayleyS_sub_one_le z'
  have htt : ‖t * t'‖ ≤ 1 / 4 := by
    calc ‖t * t'‖ ≤ ‖t‖ * ‖t'‖ := norm_mul_le _ _
      _ ≤ (1 / 2) * (1 / 2) := by gcongr <;> linarith
      _ = 1 / 4 := by norm_num
  have hun := norm_inv_le htt hu
  have hu1 : u - 1 = -(u * (t * t')) := by
    rw [mul_add, mul_one] at hu
    rw [← hu]
    abel
  have e1 : (t + t') * u - t - t' = -((t + t') * (u * (t * t'))) := by
    rw [← mul_neg, ← hu1, mul_sub, mul_one]
    abel
  have e2 : s * s' - s - s' + 1 = (s - 1) * (s' - 1) := by ring
  have hdev : ofCayley ((t + t') * u) (s * s') - z - z' =
      ((2 : F) • ((t + t') * u - t - t') +
        algebraMap F (F ⊗[ℚ] A) (s * s' - s - s' + 1), 2 * (s * s' - s - s' + 1)) := by
    conv_lhs => rw [← ofCayley_cayley z, ← ofCayley_cayley z']
    exact ofCayley_sub_sub _ _ _ _ _ _
  rw [hdev, e1, e2]
  have hτ : ‖-((t + t') * (u * (t * t')))‖ ≤
      1 * ((2 * ‖(1 : F ⊗[ℚ] A)‖) * ((kappa A F * ‖z‖) * (kappa A F * ‖z'‖))) := by
    rw [norm_neg]
    calc ‖(t + t') * (u * (t * t'))‖ ≤ ‖t + t'‖ * (‖u‖ * (‖t‖ * ‖t'‖)) := by
          refine (norm_mul_le _ _).trans ?_
          gcongr
          refine (norm_mul_le _ _).trans ?_
          gcongr
          exact norm_mul_le _ _
      _ ≤ 1 * ((2 * ‖(1 : F ⊗[ℚ] A)‖) * ((kappa A F * ‖z‖) * (kappa A F * ‖z'‖))) := by
          gcongr
          calc ‖t + t'‖ ≤ ‖t‖ + ‖t'‖ := norm_add_le _ _
            _ ≤ 1 := by linarith
  have hc : ‖(s - 1) * (s' - 1)‖ ≤ (kappa A F * ‖z‖) * (kappa A F * ‖z'‖) := by
    rw [norm_mul]
    gcongr
  calc _ ≤ (‖(2 : F)‖ + ‖(1 : F ⊗[ℚ] A)‖) *
        (‖-((t + t') * (u * (t * t')))‖ + ‖(s - 1) * (s' - 1)‖) := norm_pair_le _ _
    _ ≤ (‖(2 : F)‖ + ‖(1 : F ⊗[ℚ] A)‖) *
        (1 * ((2 * ‖(1 : F ⊗[ℚ] A)‖) * ((kappa A F * ‖z‖) * (kappa A F * ‖z'‖))) +
          (kappa A F * ‖z‖) * (kappa A F * ‖z'‖)) := by gcongr
    _ ≤ devConst A F * ‖z‖ * ‖z'‖ := by
        unfold devConst
        have h0 : 0 ≤ (‖(2 : F)‖ + ‖(1 : F ⊗[ℚ] A)‖) * kappa A F ^ 2 * (‖z‖ * ‖z'‖) := by
          positivity
        nlinarith

/-- **Quadratic deviation of the quotient.** If `κ‖z‖ ≤ 1/2`, `κ‖z'‖ ≤ 1/2` and
`u (1 - t t') = 1`, the vector `ofCayley ((t' - t) u) (s⁻¹ s')` differs from `z' - z` by at most
`K ‖z' - z‖ ‖z‖`. -/
private theorem norm_inv_mul_dev_le (z z' : (F ⊗[ℚ] A) × F) (hz : kappa A F * ‖z‖ ≤ 1 / 2)
    (hz' : kappa A F * ‖z'‖ ≤ 1 / 2) {u : F ⊗[ℚ] A}
    (hu : u * (1 + -cayleyT z * cayleyT z') = 1) :
    ‖ofCayley ((-cayleyT z + cayleyT z') * u) ((cayleyS z)⁻¹ * cayleyS z') - z' + z‖ ≤
      devConst A F * ‖z' - z‖ * ‖z‖ := by
  set t := cayleyT z with ht_def
  set t' := cayleyT z' with ht'_def
  set s := cayleyS z with hs_def
  set s' := cayleyS z' with hs'_def
  have hκ := kappa_nonneg (F := F) (A := A)
  have ht : ‖t‖ ≤ kappa A F * ‖z‖ := norm_cayleyT_le z
  have ht' : ‖t'‖ ≤ kappa A F * ‖z'‖ := norm_cayleyT_le z'
  have hs : ‖s - 1‖ ≤ kappa A F * ‖z‖ := norm_cayleyS_sub_one_le z
  have hdt : ‖t' - t‖ ≤ kappa A F * ‖z' - z‖ := by
    rw [ht_def, ht'_def, cayleyT_sub]
    exact norm_cayleyT_le _
  have hds : ‖s' - s‖ ≤ kappa A F * ‖z' - z‖ := norm_cayleyS_sub_le z z'
  have htt : ‖-t * t'‖ ≤ 1 / 4 := by
    calc ‖-t * t'‖ ≤ ‖-t‖ * ‖t'‖ := norm_mul_le _ _
      _ = ‖t‖ * ‖t'‖ := by rw [norm_neg]
      _ ≤ (1 / 2) * (1 / 2) := by gcongr <;> linarith
      _ = 1 / 4 := by norm_num
  have hun := norm_inv_le htt hu
  have hsn : ‖s‖⁻¹ ≤ 2 := by
    have h1 : ‖(1 : F)‖ - ‖s‖ ≤ ‖1 - s‖ := norm_sub_norm_le _ _
    rw [norm_one, norm_sub_rev] at h1
    exact inv_le_of_inv_le₀ two_pos (by linarith)
  have hs0 : s ≠ 0 := by
    intro h0
    have h1 := hs
    rw [h0, zero_sub, norm_neg, norm_one] at h1
    linarith
  have hu1 : u - 1 = u * (t * t') := by
    rw [mul_add, mul_one] at hu
    rw [← hu, neg_mul, mul_neg]
    abel
  have e1 : (-t + t') * u - t' + t = (t' - t) * (u * (t * t')) := by
    rw [← hu1]
    noncomm_ring
  have e2 : s⁻¹ * s' - s' + s - 1 = (s' - s) * (1 - s) * s⁻¹ := by
    field_simp
    ring
  have hdev : ofCayley ((-t + t') * u) (s⁻¹ * s') - z' + z =
      ((2 : F) • ((-t + t') * u - t' + t) +
        algebraMap F (F ⊗[ℚ] A) (s⁻¹ * s' - s' + s - 1), 2 * (s⁻¹ * s' - s' + s - 1)) := by
    conv_lhs => rw [← ofCayley_cayley z, ← ofCayley_cayley z']
    exact ofCayley_sub_add _ _ _ _ _ _
  rw [hdev, e1, e2]
  have hτ : ‖(t' - t) * (u * (t * t'))‖ ≤
      (kappa A F * ‖z' - z‖) * ((2 * ‖(1 : F ⊗[ℚ] A)‖) * ((kappa A F * ‖z‖) * (1 / 2))) := by
    calc ‖(t' - t) * (u * (t * t'))‖ ≤ ‖t' - t‖ * (‖u‖ * (‖t‖ * ‖t'‖)) := by
          refine (norm_mul_le _ _).trans ?_
          gcongr
          refine (norm_mul_le _ _).trans ?_
          gcongr
          exact norm_mul_le _ _
      _ ≤ _ := by gcongr; linarith
  have hc : ‖(s' - s) * (1 - s) * s⁻¹‖ ≤ (kappa A F * ‖z' - z‖) * (kappa A F * ‖z‖) * 2 := by
    rw [norm_mul, norm_mul, norm_inv, norm_sub_rev 1 s]
    gcongr
  calc _ ≤ (‖(2 : F)‖ + ‖(1 : F ⊗[ℚ] A)‖) *
        (‖(t' - t) * (u * (t * t'))‖ + ‖(s' - s) * (1 - s) * s⁻¹‖) := norm_pair_le _ _
    _ ≤ (‖(2 : F)‖ + ‖(1 : F ⊗[ℚ] A)‖) *
        ((kappa A F * ‖z' - z‖) * ((2 * ‖(1 : F ⊗[ℚ] A)‖) * ((kappa A F * ‖z‖) * (1 / 2))) +
          (kappa A F * ‖z' - z‖) * (kappa A F * ‖z‖) * 2) := by gcongr
    _ ≤ devConst A F * ‖z' - z‖ * ‖z‖ := by
        unfold devConst
        have h0 : 0 ≤ (‖(2 : F)‖ + ‖(1 : F ⊗[ℚ] A)‖) * kappa A F ^ 2 * (‖z' - z‖ * ‖z‖) := by
          positivity
        have h1 := norm_nonneg (1 : F ⊗[ℚ] A)
        nlinarith

omit [CharZero F] in
private theorem tensor_completeSpace [CompleteSpace F] : CompleteSpace (F ⊗[ℚ] A) :=
  FiniteDimensional.complete F _

variable [IsUltrametricDist F] [CompleteSpace F]

omit [CharZero F] in
/-- **Cayley coordinates form an ultrametric group chart.** Let `A` be finite-dimensional over
`ℚ`, let `F` be a complete ultrametric nontrivially normed field that is a `ℚ`-algebra, let `x` be
a point whose centralizer
subalgebra in `F ⊗[ℚ] A` is commutative, and let `b` be a basis of the tangent space of its
ordinary centralizer: every `b i` is tangent, every tangent vector is a combination of the `b i`,
and the only vanishing combination is the trivial one. Then on some ball of positive radius the
relation "`g` is the Cayley point of `∑ i, a i • b i`" is an ultrametric group chart of the
ordinary centralizer. -/
theorem exists_isUltrametricGroupChart_cayley (x : σ.rationalInvolution.Points F)
    (hcomm : ∀ a ∈ Subalgebra.centralizer F {(x.1.1 : F ⊗[ℚ] A)},
      ∀ b ∈ Subalgebra.centralizer F {(x.1.1 : F ⊗[ℚ] A)}, Commute a b)
    {d : ℕ} (b : Fin d → (F ⊗[ℚ] A) × F)
    (htan : ∀ i, IsCentralizerTangent (AlgHom.id ℚ F) x (b i))
    (hspan : ∀ z, IsCentralizerTangent (AlgHom.id ℚ F) x z →
      ∃ a : Fin d → F, z = ∑ i, a i • b i)
    (hinj : ∀ a : Fin d → F, ∑ i, a i • b i = 0 → a = 0) :
    ∃ r > 0, IsUltrametricGroupChart
      (fun (a : Fin d → F) (g : twistedCentralizer (MonoidHom.id _) x) =>
        IsCayleyPoint (∑ i, a i • b i) (g : σ.rationalInvolution.Points F)) r := by
  classical
  have := algebraRat.charZero F
  have := tensor_completeSpace (F := F) (A := A)
  let vecL : (Fin d → F) →ₗ[F] (F ⊗[ℚ] A) × F := Fintype.linearCombination F b
  have hvec : ∀ a, vecL a = ∑ i, a i • b i := fun a => Fintype.linearCombination_apply F b a
  have hker : LinearMap.ker vecL = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro a ha
    exact hinj a ((hvec a).symm.trans ha)
  obtain ⟨ℓ, hℓ⟩ := vecL.exists_leftInverse_of_injective hker
  have hℓa : ∀ a, ℓ (vecL a) = a := fun a => LinearMap.congr_fun hℓ a
  let ℓc := LinearMap.toContinuousLinearMap ℓ
  let vc := LinearMap.toContinuousLinearMap vecL
  set Cl := ‖ℓc‖ with hCl
  set Cv := ‖vc‖ with hCv
  set κ := kappa A F with hκ_def
  set Kd := devConst A F with hK_def
  have hCl0 : 0 ≤ Cl := by rw [hCl]; exact ContinuousLinearMap.opNorm_nonneg _
  have hCv0 : 0 ≤ Cv := by rw [hCv]; exact ContinuousLinearMap.opNorm_nonneg _
  have hκ0 : 0 ≤ κ := kappa_nonneg
  have hK0 : 0 ≤ Kd := devConst_nonneg
  have hcoord : ∀ a : Fin d → F, ‖a‖ ≤ Cl * ‖vecL a‖ := fun a => by
    calc ‖a‖ = ‖ℓc (vecL a)‖ := by
          rw [show ℓc (vecL a) = ℓ (vecL a) from rfl, hℓa]
      _ ≤ Cl * ‖vecL a‖ := ℓc.le_opNorm _
  have hvb : ∀ a, ‖vecL a‖ ≤ Cv * ‖a‖ := fun a => vc.le_opNorm a
  have h2 : (0 : ℝ) < ‖(2 : F)‖ := norm_pos_iff.mpr two_ne_zero
  set δ : ℝ := min (1 / 2) (‖(2 : F)‖ / 4) with hδ_def
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ1 : δ ≤ 1 / 2 := min_le_left _ _
  have hδ2 : δ ≤ ‖(2 : F)‖ / 4 := min_le_right _ _
  set ρ₀ : ℝ := δ / (κ + 1) with hρ₀_def
  have hρ₀ : 0 < ρ₀ := by positivity
  have hκρ : κ * ρ₀ ≤ δ := by
    rw [hρ₀_def, mul_div_assoc', div_le_iff₀ (by linarith)]
    nlinarith
  set P : ℝ := (Cl + 1) * (Kd + 1) * (Cv + 1) ^ 2 with hP_def
  have hP : 0 < P := by positivity
  set r : ℝ := min (ρ₀ / (Cv + 1)) (1 / P) with hr_def
  have hr : 0 < r := lt_min (by positivity) (by positivity)
  have hr1 : r * (Cv + 1) ≤ ρ₀ := by
    have := min_le_left (ρ₀ / (Cv + 1)) (1 / P)
    rwa [← hr_def, le_div_iff₀ (by linarith)] at this
  have hr2 : r * P ≤ 1 := by
    have := min_le_right (ρ₀ / (Cv + 1)) (1 / P)
    rwa [← hr_def, le_div_iff₀ hP] at this
  -- small coordinates give small vectors
  have hsmall : ∀ a : Fin d → F, ‖a‖ ≤ r → κ * ‖vecL a‖ ≤ δ := by
    intro a ha
    have h1 : ‖vecL a‖ ≤ ρ₀ := by
      calc ‖vecL a‖ ≤ Cv * ‖a‖ := hvb a
        _ ≤ (Cv + 1) * r := by gcongr; linarith
        _ = r * (Cv + 1) := mul_comm _ _
        _ ≤ ρ₀ := hr1
    calc κ * ‖vecL a‖ ≤ κ * ρ₀ := by gcongr
      _ ≤ δ := hκρ
  have hhalf : ∀ a : Fin d → F, ‖a‖ ≤ r → κ * ‖vecL a‖ ≤ 1 / 2 :=
    fun a ha => (hsmall a ha).trans hδ1
  -- the quadratic deviation is dominated in coordinates
  have hquad : ∀ a c : Fin d → F, ‖a‖ ≤ r → Cl * (Kd * ‖vecL c‖ * ‖vecL a‖) ≤ ‖c‖ := by
    intro a c ha
    have hc0 := norm_nonneg c
    have hmono : Cl * Kd * Cv ^ 2 ≤ P := by
      rw [hP_def]
      gcongr <;> linarith
    calc Cl * (Kd * ‖vecL c‖ * ‖vecL a‖) ≤ Cl * (Kd * (Cv * ‖c‖) * (Cv * r)) := by
          gcongr
          · exact hvb c
          · exact (hvb a).trans (by gcongr)
      _ = (Cl * Kd * Cv ^ 2) * r * ‖c‖ := by ring
      _ ≤ P * r * ‖c‖ := by gcongr
      _ = (r * P) * ‖c‖ := by ring
      _ ≤ 1 * ‖c‖ := by gcongr
      _ = ‖c‖ := one_mul _
  have htanv : ∀ a : Fin d → F, IsCentralizerTangent (AlgHom.id ℚ F) x (vecL a) := by
    intro a
    rw [hvec]
    exact isCentralizerTangent_id_sum Finset.univ htan a
  -- an inverse of `1 + w` for small `w`
  have hinv : ∀ w : F ⊗[ℚ] A, ‖w‖ ≤ 1 / 4 →
      ∃ u : F ⊗[ℚ] A, u * (1 + w) = 1 ∧ (1 + w) * u = 1 := by
    intro w hw
    have hw' : ‖-w‖ < 1 := by rw [norm_neg]; linarith
    let U := Units.oneSub (-w) hw'
    have hU : ((U : (F ⊗[ℚ] A)ˣ) : F ⊗[ℚ] A) = 1 + w := by
      change 1 - -w = 1 + w
      rw [sub_neg_eq_add]
    refine ⟨((U⁻¹ : (F ⊗[ℚ] A)ˣ) : F ⊗[ℚ] A), ?_, ?_⟩
    · rw [← hU]
      exact U.inv_mul
    · rw [← hU]
      exact U.mul_inv
  have hTT : ∀ a a' : Fin d → F, ‖a‖ ≤ r → ‖a'‖ ≤ r →
      ‖cayleyT (vecL a) * cayleyT (vecL a')‖ ≤ 1 / 4 := by
    intro a a' ha ha'
    calc ‖cayleyT (vecL a) * cayleyT (vecL a')‖
        ≤ ‖cayleyT (vecL a)‖ * ‖cayleyT (vecL a')‖ := norm_mul_le _ _
      _ ≤ (1 / 2) * (1 / 2) := by
          gcongr
          · exact (norm_cayleyT_le _).trans (hhalf a ha)
          · exact (norm_cayleyT_le _).trans (hhalf a' ha')
      _ = 1 / 4 := by norm_num
  refine ⟨r, hr, ?_, ?_, ?_, ?_⟩
  · -- existence of points
    intro a ha
    have hz := htanv a
    have hu : IsUnit (1 - cayleyT (vecL a)) := by
      apply isUnit_one_sub_of_norm_lt_one
      have := (norm_cayleyT_le (vecL a)).trans (hhalf a ha)
      linarith
    have hs : cayleyS (vecL a) ≠ 0 := by
      intro h0
      have := (norm_cayleyS_sub_one_le (vecL a)).trans (hhalf a ha)
      rw [h0, zero_sub, norm_neg, norm_one] at this
      linarith
    obtain ⟨g, hg, hcay⟩ := exists_isCayleyPoint hz hu hs
    refine ⟨⟨g, hg⟩, ?_⟩
    rw [← hvec]
    exact hcay
  · -- injectivity
    intro a a' g ha ha' hag ha'g
    rw [← hvec] at hag ha'g
    have hss : cayleyS (vecL a) + cayleyS (vecL a') ≠ 0 := by
      intro h0
      have e : (2 : F) = -((cayleyS (vecL a) - 1) + (cayleyS (vecL a') - 1)) := by
        linear_combination h0
      have hb : ‖(2 : F)‖ ≤ δ + δ := by
        rw [e, norm_neg]
        refine (norm_add_le _ _).trans ?_
        gcongr
        · exact (norm_cayleyS_sub_one_le _).trans (hsmall a ha)
        · exact (norm_cayleyS_sub_one_le _).trans (hsmall a' ha')
      linarith
    have he := hag.eq_of_eq ha'g hss
    rw [← hℓa a, he, hℓa]
  · -- products
    intro a a' g g' ha ha' hag ha'g
    rw [← hvec] at hag ha'g
    obtain ⟨u, hu, hu'⟩ := hinv _ (hTT a a' ha ha')
    obtain ⟨hwt, hwc⟩ := IsCayleyPoint.mul hcomm g.2 g'.2 (htanv a) (htanv a') hag ha'g hu hu'
    obtain ⟨w, hw⟩ := hspan _ hwt
    refine ⟨w, ?_, ?_⟩
    · rw [← hw]
      exact hwc
    · have hdev := norm_mul_dev_le (vecL a) (vecL a') (hhalf a ha) (hhalf a' ha') hu
      have hlin : vecL (w - (a + a')) =
          ofCayley ((cayleyT (vecL a) + cayleyT (vecL a')) * u)
            (cayleyS (vecL a) * cayleyS (vecL a')) - vecL a - vecL a' := by
        rw [map_sub, map_add, hvec w, ← hw]
        abel
      calc ‖w - (a + a')‖ ≤ Cl * ‖vecL (w - (a + a'))‖ := hcoord _
        _ ≤ Cl * (Kd * ‖vecL a‖ * ‖vecL a'‖) := by rw [hlin]; gcongr
        _ = Cl * (Kd * ‖vecL a'‖ * ‖vecL a‖) := by ring
        _ ≤ ‖a'‖ := hquad a a' ha
  · -- quotients
    intro a a' g g' ha ha' hag ha'g
    rw [← hvec] at hag ha'g
    obtain ⟨hρ, hxt⟩ := (htanv a).cayley
    have hginv := hag.inv hρ
    have hzinv : IsCentralizerTangent (AlgHom.id ℚ F) x
        (ofCayley (-cayleyT (vecL a)) (cayleyS (vecL a))⁻¹) := by
      rw [isCentralizerTangent_id_ofCayley_iff]
      exact ⟨by rw [involution_neg, hρ], hxt.neg_right⟩
    have hT : cayleyT (ofCayley (-cayleyT (vecL a)) (cayleyS (vecL a))⁻¹) =
        -cayleyT (vecL a) := cayleyT_ofCayley _ _
    have hS : cayleyS (ofCayley (-cayleyT (vecL a)) (cayleyS (vecL a))⁻¹) =
        (cayleyS (vecL a))⁻¹ := cayleyS_ofCayley _ _
    have hsm : ‖cayleyT (ofCayley (-cayleyT (vecL a)) (cayleyS (vecL a))⁻¹) *
        cayleyT (vecL a')‖ ≤ 1 / 4 := by
      rw [hT, neg_mul, norm_neg]
      exact hTT a a' ha ha'
    obtain ⟨u, hu, hu'⟩ := hinv _ hsm
    obtain ⟨hwt, hwc⟩ :=
      IsCayleyPoint.mul hcomm (g⁻¹).2 g'.2 hzinv (htanv a') hginv ha'g hu hu'
    rw [hT, hS] at hwt hwc
    rw [hT] at hu
    obtain ⟨w, hw⟩ := hspan _ hwt
    refine ⟨w, ?_, ?_⟩
    · rw [← hw]
      exact hwc
    · have hdev := norm_inv_mul_dev_le (vecL a) (vecL a') (hhalf a ha) (hhalf a' ha') hu
      have hlin : vecL (w - (a' - a)) =
          ofCayley ((-cayleyT (vecL a) + cayleyT (vecL a')) * u)
            ((cayleyS (vecL a))⁻¹ * cayleyS (vecL a')) - vecL a' + vecL a := by
        rw [map_sub, map_sub, hvec w, ← hw]
        abel
      have hsub : vecL a' - vecL a = vecL (a' - a) := (map_sub _ _ _).symm
      calc ‖w - (a' - a)‖ ≤ Cl * ‖vecL (w - (a' - a))‖ := hcoord _
        _ ≤ Cl * (Kd * ‖vecL a' - vecL a‖ * ‖vecL a‖) := by rw [hlin]; gcongr
        _ = Cl * (Kd * ‖vecL (a' - a)‖ * ‖vecL a‖) := by rw [hsub]
        _ ≤ ‖a' - a‖ := hquad a (a' - a) ha

end Estimates

end Langlands.Shimura.KottwitzLocal
