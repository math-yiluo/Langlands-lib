import Langlands.Representation.RealReductive.SplitComponentProduct
import Langlands.Representation.RealReductive.PolarFactors
import Mathlib.Algebra.DirectSum.LinearMap
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-! # Weight determinants and character-square hulls -/

noncomputable section

set_option autoImplicit false

open scoped InnerProductSpace
open Langlands.Shimura

namespace Langlands.RealReductive

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸]

/-- The positive symmetrized regular trace form as an inner product. -/
@[instance_reducible]
def traceInnerProductCore (σ : AlgebraInvolution ℝ 𝔸) (hσ : σ.IsPositive) :
    InnerProductSpace.Core ℝ 𝔸 where
  inner x y := involutionTraceForm σ x y
  conj_inner_symm x y := by simpa using involutionTraceForm_comm σ y x
  re_inner_nonneg x := by
    change 0 ≤ involutionTraceForm σ x x
    by_cases h : x = 0
    · simp [h]
    · exact (involutionTraceForm_self_pos hσ h).le
  add_left x y z := by simp
  smul_left x y r := by simp [smul_eq_mul]
  definite x hx := by
    by_contra hn
    exact (involutionTraceForm_self_pos hσ hn).ne' hx

/-- The real inner product in which left multiplication by a fixed element is symmetric. -/
theorem isSymmetric_mulLeft_of_fixed (σ : AlgebraInvolution ℝ 𝔸) (hσ : σ.IsPositive)
    {X : 𝔸} (hX : σ X = X) :
    letI c := traceInnerProductCore σ hσ
    letI := c.toNormedAddCommGroup
    letI := InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℝ 𝔸)
    (LinearMap.mulLeft ℝ X).IsSymmetric := by
  intro x y
  change involutionTraceForm σ (X * x) y = involutionTraceForm σ x (X * y)
  rw [involutionTraceForm_mul_left, hX]

section Determinants

private def weightCompression (X : 𝔸) (n : ℤ) : 𝔸 →ₗ[ℝ] Module.End ℝ (weightSpace X n) where
  toFun h := subspaceRetraction (weightSpace X n) ∘ₗ LinearMap.mulLeft ℝ h ∘ₗ
    (weightSpace X n).subtype
  map_add' h k := by ext x; simp [add_mul]
  map_smul' c h := by ext x; simp

private theorem weight_mapsTo {X h : 𝔸} (hh : Commute h X) (n : ℤ) :
    Set.MapsTo (LinearMap.mulLeft ℝ h) (weightSpace X n) (weightSpace X n) := by
  intro x hx
  have hx' := Module.End.mem_eigenspace_iff.mp hx
  apply Module.End.mem_eigenspace_iff.mpr
  change X * x = (n : ℝ) • x at hx'
  change X * (h * x) = (n : ℝ) • (h * x)
  rw [← mul_assoc, ← hh.eq, mul_assoc, hx', mul_smul_comm]

private theorem weightCompression_eq_restrict {X h : 𝔸} (hh : Commute h X) (n : ℤ) :
    weightCompression X n h = (LinearMap.mulLeft ℝ h).restrict (weight_mapsTo hh n) := by
  apply LinearMap.ext
  intro x
  have hretract (y : weightSpace X n) : subspaceRetraction (weightSpace X n) y = y :=
    LinearMap.congr_fun (subspaceRetraction_comp_subtype _) y
  exact hretract ((LinearMap.mulLeft ℝ h).restrict (weight_mapsTo hh n) x)

private theorem weightDeterminant_eq_det (X : 𝔸) (n : ℤ) (h : 𝔸) :
    weightDeterminant X n h = LinearMap.det (weightCompression X n h) := rfl

private theorem weightDeterminant_one (X : 𝔸) (n : ℤ) : weightDeterminant X n 1 = 1 := by
  rw [weightDeterminant_eq_det, weightCompression_eq_restrict (Commute.one_left X)]
  have he : (LinearMap.mulLeft ℝ (1 : 𝔸)).restrict (weight_mapsTo (Commute.one_left X) n) =
      LinearMap.id := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change (1 : 𝔸) * x = x
    rw [one_mul]
  rw [he, LinearMap.det_id]

private theorem weightDeterminant_mul {X h k : 𝔸} (hh : Commute h X) (hk : Commute k X)
    (n : ℤ) : weightDeterminant X n (h * k) = weightDeterminant X n h * weightDeterminant X n k := by
  simp only [weightDeterminant_eq_det, weightCompression_eq_restrict hh,
    weightCompression_eq_restrict hk, weightCompression_eq_restrict (hh.mul_left hk)]
  rw [← LinearMap.det_comp]
  apply congrArg LinearMap.det
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change (h * k) * x = h * (k * x)
  rw [mul_assoc]

omit [Algebra ℝ 𝔸] in
private theorem commute_units_inv {X : 𝔸} {u : 𝔸ˣ} (hu : Commute (u : 𝔸) X) :
    Commute (↑(u⁻¹) : 𝔸) X := hu.units_inv_left

private theorem weightDeterminant_ne_zero {X : 𝔸} {u : 𝔸ˣ} (hu : Commute (u : 𝔸) X)
    (n : ℤ) : weightDeterminant X n (u : 𝔸) ≠ 0 := by
  have h := weightDeterminant_mul hu (commute_units_inv hu) n
  rw [Units.mul_inv, weightDeterminant_one] at h
  intro hz
  rw [hz, zero_mul] at h
  exact one_ne_zero h

variable [FiniteDimensional ℝ 𝔸]

private theorem finite_weights (X : 𝔸) : {n : ℤ | weightSpace X n ≠ ⊥}.Finite := by
  let f : Module.End ℝ 𝔸 := LinearMap.mulLeft ℝ X
  exact f.finite_hasEigenvalue.preimage (Int.cast_injective (α := ℝ)).injOn

omit [FiniteDimensional ℝ 𝔸] in
private theorem weightDeterminant_eq_one_of_bot {X : 𝔸} {n : ℤ} (h : weightSpace X n = ⊥)
    (a : 𝔸) : weightDeterminant X n a = 1 := by
  rw [weightDeterminant_eq_det]
  have : Subsingleton (weightSpace X n) := Submodule.subsingleton_iff_eq_bot.2 h
  exact LinearMap.det_eq_one_of_subsingleton _

private theorem weightFinprod_eq_prod (X : 𝔸) (a : 𝔸) (F : ℤ → ℝ → ℝ)
    (hF : ∀ n, F n 1 = 1) :
    (∏ᶠ n : ℤ, F n (weightDeterminant X n a)) =
      ∏ n ∈ (finite_weights X).toFinset, F n (weightDeterminant X n a) := by
  apply finprod_eq_prod_of_mulSupport_subset
  intro n hn
  by_contra hn'
  have hb : weightSpace X n = ⊥ := by simpa using hn'
  exact hn ((congrArg (F n) (weightDeterminant_eq_one_of_bot hb a)).trans (hF n))

private theorem weightCharacter_eq_prod (X a : 𝔸) :
    weightCharacter X a = ∏ n ∈ (finite_weights X).toFinset, weightDeterminant X n a ^ n :=
  weightFinprod_eq_prod X a (fun n t => t ^ n) one_zpow

@[simp] theorem weightCharacter_one (X : 𝔸) : weightCharacter X 1 = 1 := by
  simp [weightCharacter_eq_prod, weightDeterminant_one]

/-- The weight character is multiplicative on the elements commuting with its weight. -/
theorem weightCharacter_mul {X h k : 𝔸} (hh : Commute h X) (hk : Commute k X) :
    weightCharacter X (h * k) = weightCharacter X h * weightCharacter X k := by
  simp only [weightCharacter_eq_prod, weightDeterminant_mul hh hk, mul_zpow, Finset.prod_mul_distrib]

/-- The weight character of a commuting unit is nonzero. -/
theorem weightCharacter_ne_zero {X : 𝔸} {u : 𝔸ˣ} (hu : Commute (u : 𝔸) X) :
    weightCharacter X (u : 𝔸) ≠ 0 := by
  rw [weightCharacter_eq_prod]
  exact Finset.prod_ne_zero_iff.mpr fun n _ => zpow_ne_zero _ (weightDeterminant_ne_zero hu n)

private theorem weightCharacter_inv {X : 𝔸} {u : 𝔸ˣ} (hu : Commute (u : 𝔸) X) :
    weightCharacter X (↑(u⁻¹) : 𝔸) = (weightCharacter X (u : 𝔸))⁻¹ := by
  have h := weightCharacter_mul (commute_units_inv hu) hu
  rw [Units.inv_mul, weightCharacter_one] at h
  exact eq_inv_of_mul_eq_one_left h.symm

private theorem weightDeterminant_polynomial (X : 𝔸) (n : ℤ) :
    weightDeterminant X n ∈ polynomialFunctions 𝔸 := by
  classical
  let b := Module.finBasis ℝ (weightSpace X n)
  simp_rw [show weightDeterminant X n = fun h =>
      Matrix.det (LinearMap.toMatrix b b (weightCompression X n h)) by
    funext h
    rw [weightDeterminant_eq_det, LinearMap.det_toMatrix]]
  let L (i j : _) : Module.Dual ℝ 𝔸 :=
    (b.coord i).comp ((LinearMap.applyₗ (b j)).comp (weightCompression X n))
  rw [show (fun h => (LinearMap.toMatrix b b (weightCompression X n h)).det) =
      ∑ e : Equiv.Perm _, (fun _ : 𝔸 => ((Equiv.Perm.sign e : ℤˣ) : ℤ) : 𝔸 → ℝ) *
        ∏ i, (L (e i) i : 𝔸 → ℝ) by
    funext h
    simp [Matrix.det_apply, Finset.sum_apply, Finset.prod_apply, L,
      LinearMap.toMatrix_apply, Units.smul_def, zsmul_eq_mul]]
  exact Subalgebra.sum_mem _ fun e _ =>
    Subalgebra.mul_mem _ (const_mem_polynomialFunctions _)
      (Subalgebra.prod_mem _ fun _ _ => dual_mem_polynomialFunctions _)

private theorem weightSquareEquation_polynomial (X : 𝔸) :
    weightSquareEquation X ∈ polynomialFunctions 𝔸 := by
  classical
  have h (e : ℤ → ℕ) : (fun a => ∏ᶠ n : ℤ, weightDeterminant X n a ^ e n) ∈
      polynomialFunctions 𝔸 := by
    rw [show (fun a => ∏ᶠ n : ℤ, weightDeterminant X n a ^ e n) =
        ∏ n ∈ (finite_weights X).toFinset, weightDeterminant X n ^ e n by
      funext a
      simpa only [Finset.prod_apply, Pi.pow_apply] using
        weightFinprod_eq_prod X a (fun n t => t ^ e n) (fun _ => one_pow _)]
    exact Subalgebra.prod_mem _ fun n _ => Subalgebra.pow_mem _ (weightDeterminant_polynomial X n) _
  exact Subalgebra.sub_mem _ (h fun n => 2 * n.toNat) (h fun n => 2 * (-n).toNat)

private theorem weightSquareEquation_eq_zero_iff {X : 𝔸} {u : 𝔸ˣ} (hu : Commute (u : 𝔸) X) :
    weightSquareEquation X (u : 𝔸) = 0 ↔ weightCharacter X (u : 𝔸) ^ 2 = 1 := by
  classical
  rw [weightSquareEquation, weightCharacter_eq_prod,
    weightFinprod_eq_prod X (u : 𝔸) (fun n t => t ^ (2 * n.toNat)) (fun _ => one_pow _),
    weightFinprod_eq_prod X (u : 𝔸) (fun n t => t ^ (2 * (-n).toNat)) (fun _ => one_pow _),
    sub_eq_zero, ← Finset.prod_pow]
  have hz (n : ℤ) := weightDeterminant_ne_zero hu n
  have he (n : ℤ) : (weightDeterminant X n (u : 𝔸) ^ n) ^ (2 : ℕ) =
      weightDeterminant X n (u : 𝔸) ^ (2 * n.toNat) /
      weightDeterminant X n (u : 𝔸) ^ (2 * (-n).toNat) := by
    rw [← zpow_natCast_sub_natCast₀ (hz n), ← zpow_natCast, ← zpow_mul]
    congr 1
    omega
  simp_rw [he]
  rw [Finset.prod_div_distrib, div_eq_one_iff_eq]
  exact Finset.prod_ne_zero_iff.mpr fun n _ => pow_ne_zero _ (hz n)

variable [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]

/-- The weight character is continuous on any family of commuting units. -/
theorem continuous_weightCharacter_units {T : Type*} [TopologicalSpace T] {X : 𝔸}
    {f : T → 𝔸ˣ} (hf : Continuous f) (hX : ∀ t, Commute (f t : 𝔸) X) :
    Continuous (fun t => weightCharacter X (f t : 𝔸)) := by
  simp_rw [weightCharacter_eq_prod]
  exact continuous_finsetProd _ fun n _ =>
    ((continuous_of_mem_polynomialFunctions (weightDeterminant_polynomial X n)).comp
      (Units.continuous_val.comp hf)).zpow₀ n (fun t => Or.inl (weightDeterminant_ne_zero (hX t) n))

end Determinants

/-- Applying the algebra exponential to an eigenvector of left multiplication exponentiates
its eigenvalue. -/
theorem exp_mul_of_mul_eq_smul {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B]
    {Y x : B} {a : ℝ} (h : Y * x = a • x) :
    NormedSpace.exp Y * x = Real.exp a • x := by
  let L := (ContinuousLinearMap.mul ℝ B).flip x
  have hp (n : ℕ) : Y ^ n * x = a ^ n • x := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', mul_assoc, ih, mul_smul_comm, h, smul_smul, pow_succ]
  change L (NormedSpace.exp Y) = Real.exp a • x
  let S := (ContinuousLinearMap.id ℝ ℝ).smulRight x
  change L (NormedSpace.exp Y) = S (Real.exp a)
  simp only [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum ℝ]
  rw [L.map_tsum (NormedSpace.expSeries_summable' (𝕂 := ℝ) Y),
    S.map_tsum (NormedSpace.expSeries_summable' (𝕂 := ℝ) a)]
  apply tsum_congr
  intro n
  change (((n.factorial : ℝ)⁻¹) • Y ^ n) * x = (((n.factorial : ℝ)⁻¹) • a ^ n) • x
  rw [smul_mul_assoc, hp, smul_smul, smul_eq_mul]

private theorem commute_involution {σ : AlgebraInvolution ℝ 𝔸} {X h : 𝔸}
    (hX : σ X = X) (hh : Commute h X) : Commute (σ h) X := by
  show σ h * X = X * σ h
  simpa only [σ.apply_mul, hX] using (congrArg σ hh.eq).symm

variable [FiniteDimensional ℝ 𝔸]

private theorem weightDeterminant_involution (σ : AlgebraInvolution ℝ 𝔸) (hσ : σ.IsPositive)
    {X h : 𝔸} (hX : σ X = X) (hh : Commute h X) (n : ℤ) :
    weightDeterminant X n (σ h) = weightDeterminant X n h := by
  let c := traceInnerProductCore σ hσ
  let := c.toNormedAddCommGroup
  let := InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℝ 𝔸)
  let A := weightCompression X n (σ h)
  let B := weightCompression X n h
  have hA : A = B.adjoint := (LinearMap.eq_adjoint_iff A B).mpr fun x y => by
    change involutionTraceForm σ (↑(A x)) y = involutionTraceForm σ x (↑(B y))
    dsimp only [A, B]
    rw [weightCompression_eq_restrict (commute_involution hX hh),
      weightCompression_eq_restrict hh]
    change involutionTraceForm σ (σ h * x) y = involutionTraceForm σ x (h * y)
    rw [involutionTraceForm_mul_left, σ.apply_apply]
  change LinearMap.det A = LinearMap.det B
  let b := stdOrthonormalBasis ℝ (weightSpace X n)
  rw [hA, ← LinearMap.det_toMatrix b.toBasis, ← LinearMap.det_toMatrix b.toBasis B,
    LinearMap.toMatrix_adjoint, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.det_transpose]

/-- Involution leaves the weight character unchanged on the centralizer of a fixed weight. -/
theorem weightCharacter_involution (σ : AlgebraInvolution ℝ 𝔸) (hσ : σ.IsPositive)
    {X h : 𝔸} (hX : σ X = X) (hh : Commute h X) :
    weightCharacter X (σ h) = weightCharacter X h := by
  simp only [weightCharacter_eq_prod, weightDeterminant_involution σ hσ hX hh]

section Exponential

variable [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]

private def moduleExp (Y : 𝔸) : 𝔸 :=
  letI := moduleNormedRing 𝔸
  NormedSpace.exp Y

private theorem moduleExp_mul {Y x : 𝔸} {a : ℝ} (h : Y * x = a • x) :
    moduleExp Y * x = Real.exp a • x := by
  let := moduleNormedRing 𝔸
  let := moduleNormedAlgebra 𝔸
  have := moduleNormedRing_completeSpace 𝔸
  exact exp_mul_of_mul_eq_smul h

private theorem commute_moduleExp {X Y : 𝔸} (h : Commute Y X) :
    Commute (moduleExp Y) X := by
  let := moduleNormedRing 𝔸
  exact h.exp_left

private theorem weightDeterminant_exp (σ : AlgebraInvolution ℝ 𝔸) (hσ : σ.IsPositive)
    {X Y : 𝔸} (hY : σ Y = Y) (hXY : Commute Y X) (n : ℤ) :
    weightDeterminant X n (moduleExp Y) =
      Real.exp (LinearMap.trace ℝ (weightSpace X n) (weightCompression X n Y)) := by
  classical
  let c := traceInnerProductCore σ hσ
  let := c.toNormedAddCommGroup
  let := InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℝ 𝔸)
  let A := weightCompression X n Y
  let B := weightCompression X n (moduleExp Y)
  have hs : A.IsSymmetric := by
    rw [show A = (LinearMap.mulLeft ℝ Y).restrict (weight_mapsTo hXY n) from
      weightCompression_eq_restrict hXY n]
    exact (isSymmetric_mulLeft_of_fixed σ hσ hY).restrict_invariant _
  let b := (hs.eigenvectorBasis rfl).toBasis
  let μ := hs.eigenvalues rfl
  have hb (i : _) : B (b i) = Real.exp (μ i) • b i := by
    have he := hs.apply_eigenvectorBasis rfl i
    change A (b i) = μ i • b i at he
    have he' : Y * (b i : 𝔸) = μ i • (b i : 𝔸) := by
      have h := congrArg (fun z : weightSpace X n => (z : 𝔸)) he
      dsimp only [A] at h
      rw [weightCompression_eq_restrict hXY] at h
      exact h
    apply Subtype.ext
    change (↑(B (b i)) : 𝔸) = Real.exp (μ i) • (b i : 𝔸)
    dsimp only [B]
    rw [weightCompression_eq_restrict (commute_moduleExp hXY)]
    exact moduleExp_mul he'
  have hmA : A.toMatrix b b = Matrix.diagonal μ := by
    simpa [b, μ, Function.comp_def] using hs.toMatrix_eigenvectorBasis rfl
  have hmB : B.toMatrix b b = Matrix.diagonal (Real.exp ∘ μ) := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [LinearMap.toMatrix_apply, hb]
    · simp [LinearMap.toMatrix_apply, hb, hij]
  change LinearMap.det B = Real.exp (LinearMap.trace ℝ (weightSpace X n) A)
  rw [← LinearMap.det_toMatrix b, LinearMap.trace_eq_matrix_trace ℝ b, hmA, hmB,
    Matrix.det_diagonal, Matrix.trace_diagonal, Real.exp_sum]
  rfl

omit [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] in
private theorem regularTrace_mul_eq_sum_weightTrace {X Y : 𝔸} (hX : IsIntegralWeight X)
    (hXY : Commute Y X) : regularTrace 𝔸 (X * Y) =
      ∑ n ∈ (finite_weights X).toFinset,
        (n : ℝ) * LinearMap.trace ℝ (weightSpace X n) (weightCompression X n Y) := by
  have hInd : iSupIndep (weightSpace X) :=
    (Module.End.eigenspaces_iSupIndep (LinearMap.mulLeft ℝ X)).comp
      (Int.cast_injective (α := ℝ))
  have hInt : DirectSum.IsInternal (weightSpace X) :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hInd hX
  have hComm : Commute (X * Y) X := (Commute.refl X).mul_left hXY
  rw [regularTrace_apply, LinearMap.trace_eq_sum_trace_restrict' hInt (finite_weights X)
    (weight_mapsTo hComm)]
  apply Finset.sum_congr rfl
  intro n _
  have hMul : (LinearMap.mulLeft ℝ (X * Y)).restrict (weight_mapsTo hComm n) =
      (n : ℝ) • weightCompression X n Y := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    rw [weightCompression_eq_restrict hXY]
    change (X * Y) * (x : 𝔸) = (n : ℝ) • (Y * (x : 𝔸))
    have hx : X * (x : 𝔸) = (n : ℝ) • (x : 𝔸) := Module.End.mem_eigenspace_iff.mp x.property
    rw [← hXY.eq, mul_assoc, hx, mul_smul_comm]
  rw [hMul, map_smul, smul_eq_mul]

private theorem real_exp_int_mul (a : ℝ) (n : ℤ) :
    Real.exp ((n : ℝ) * a) = Real.exp a ^ n := by
  cases n with
  | ofNat n => simpa using Real.exp_nat_mul a n
  | negSucc n =>
    rw [show ((Int.negSucc n : ℤ) : ℝ) = -((n + 1 : ℕ) : ℝ) by
      simp only [Int.cast_negSucc, Nat.cast_add, Nat.cast_one]]
    rw [neg_mul, Real.exp_neg, Real.exp_nat_mul, zpow_negSucc]

/-- On the exponential of a commuting fixed element, the weight character is the exponential of
the regular trace pairing with the weight. -/
theorem weightCharacter_exp (σ : AlgebraInvolution ℝ 𝔸) (hσ : σ.IsPositive)
    {X Y : 𝔸} (hX : IsIntegralWeight X) (hY : σ Y = Y) (hXY : Commute Y X) :
    letI := moduleNormedRing 𝔸
    weightCharacter X (NormedSpace.exp Y) = Real.exp (regularTrace 𝔸 (X * Y)) := by
  change weightCharacter X (moduleExp Y) = _
  rw [weightCharacter_eq_prod, regularTrace_mul_eq_sum_weightTrace hX hXY, Real.exp_sum]
  exact Finset.prod_congr rfl fun n _ => by
    rw [weightDeterminant_exp σ hσ hY hXY, real_exp_int_mul]

end Exponential

section Hull

variable {ι : Type*} {E : Set (𝔸 → ℝ)} {H : Subgroup 𝔸ˣ} {X : ι → 𝔸}

/-- All the commutator and cleared weight-character equations are polynomial functions. -/
theorem characterSquareEquations_polynomial (hE : E ⊆ polynomialFunctions 𝔸) :
    characterSquareEquations E X ⊆ polynomialFunctions 𝔸 := by
  intro p hp
  rcases hp with (hp | hp) | hp
  · exact hE hp
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hp
    obtain ⟨ℓ, rfl⟩ := hi
    exact dual_mem_polynomialFunctions
      (ℓ.comp (LinearMap.mulRight ℝ (X i) - LinearMap.mulLeft ℝ (X i)))
  · obtain ⟨i, rfl⟩ := hp
    exact weightSquareEquation_polynomial (X i)

/-- The polynomial equations cut out precisely the character-square hull among the units. -/
theorem mem_characterSquareHull_iff (hE : ∀ u : 𝔸ˣ, u ∈ H ↔ ∀ p ∈ E, p (u : 𝔸) = 0)
    (u : 𝔸ˣ) :
    u ∈ characterSquareHull H X ↔ ∀ p ∈ characterSquareEquations E X, p (u : 𝔸) = 0 := by
  constructor
  · intro hu p hp
    rcases hp with (hp | hp) | hp
    · exact (hE u).mp hu.1 p hp
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hp
      obtain ⟨ℓ, rfl⟩ := hi
      change ℓ ((u : 𝔸) * X i - X i * (u : 𝔸)) = 0
      rw [(hu.2 i).1.eq, sub_self, map_zero]
    · obtain ⟨i, rfl⟩ := hp
      exact (weightSquareEquation_eq_zero_iff (hu.2 i).1).mpr (hu.2 i).2
  · intro hu
    refine ⟨(hE u).mpr fun p hp => hu p (Or.inl (Or.inl hp)), fun i => ?_⟩
    have hc : Commute (u : 𝔸) (X i) := by
      show (u : 𝔸) * X i = X i * (u : 𝔸)
      apply sub_eq_zero.mp
      apply (Module.forall_dual_apply_eq_zero_iff ℝ _).mp
      intro ℓ
      exact hu _ (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨i, ⟨ℓ, rfl⟩⟩)))
    exact ⟨hc, (weightSquareEquation_eq_zero_iff hc).mp (hu _ (Or.inr ⟨i, rfl⟩))⟩

theorem one_mem_characterSquareHull : (1 : 𝔸ˣ) ∈ characterSquareHull H X :=
  ⟨H.one_mem, fun i => ⟨Commute.one_left _, by simp⟩⟩

theorem mul_mem_characterSquareHull {u v : 𝔸ˣ} (hu : u ∈ characterSquareHull H X)
    (hv : v ∈ characterSquareHull H X) : u * v ∈ characterSquareHull H X := by
  refine ⟨H.mul_mem hu.1 hv.1, fun i => ⟨(hu.2 i).1.mul_left (hv.2 i).1, ?_⟩⟩
  rw [Units.val_mul, weightCharacter_mul (hu.2 i).1 (hv.2 i).1, mul_pow, (hu.2 i).2,
    (hv.2 i).2, one_mul]

theorem inv_mem_characterSquareHull {u : 𝔸ˣ} (hu : u ∈ characterSquareHull H X) :
    u⁻¹ ∈ characterSquareHull H X := by
  refine ⟨H.inv_mem hu.1, fun i => ⟨commute_units_inv (hu.2 i).1, ?_⟩⟩
  rw [weightCharacter_inv (hu.2 i).1, inv_pow, (hu.2 i).2, inv_one]

theorem involution_mem_characterSquareHull (σ : AlgebraInvolution ℝ 𝔸) (hσ : σ.IsPositive)
    (hH : ∀ u ∈ H, σ.units u ∈ H) (hX : ∀ i, σ (X i) = X i)
    {u : 𝔸ˣ} (hu : u ∈ characterSquareHull H X) :
    σ.units u ∈ characterSquareHull H X := by
  refine ⟨hH u hu.1, fun i => ⟨commute_involution (hX i) (hu.2 i).1, ?_⟩⟩
  rw [σ.units_val, weightCharacter_involution σ hσ (hX i) (hu.2 i).1, (hu.2 i).2]

variable [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]

/-- The exponential of the real span meets the character-square hull only at the identity. -/
theorem expUnit_mem_characterSquareHull_eq_zero (σ : AlgebraInvolution ℝ 𝔸)
    (hσ : σ.IsPositive) (hComm : ∀ i j, Commute (X i) (X j))
    (hFix : ∀ i, σ (X i) = X i) (hInt : ∀ i, IsIntegralWeight (X i))
    {Y : 𝔸} (hY : Y ∈ Submodule.span ℝ (Set.range X))
    (hu : (letI := moduleNormedRing 𝔸
           letI := moduleNormedAlgebra 𝔸
           haveI := moduleNormedRing_completeSpace 𝔸
           LinearLieGroup.expUnit 𝔸 Y) ∈ characterSquareHull H X) : Y = 0 := by
  have hσY : σ Y = Y := by
    have hs : Submodule.span ℝ (Set.range X) ≤ LinearMap.ker (σ.linear - LinearMap.id) :=
      Submodule.span_le.mpr <| by
        rintro _ ⟨i, rfl⟩
        exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr (hFix i))
    exact sub_eq_zero.mp (LinearMap.mem_ker.mp (hs hY))
  have hCY (i : ι) : Commute Y (X i) := by
    let L := LinearMap.mulRight ℝ (X i) - LinearMap.mulLeft ℝ (X i)
    have hs : Submodule.span ℝ (Set.range X) ≤ LinearMap.ker L :=
      Submodule.span_le.mpr <| by
        rintro _ ⟨j, rfl⟩
        exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr (hComm j i).eq)
    exact sub_eq_zero.mp (LinearMap.mem_ker.mp (hs hY))
  have hTr (i : ι) : regularTrace 𝔸 (X i * Y) = 0 := by
    have h := (hu.2 i).2
    change weightCharacter (X i) (moduleExp Y) ^ 2 = 1 at h
    have he : weightCharacter (X i) (moduleExp Y) = Real.exp (regularTrace 𝔸 (X i * Y)) :=
      weightCharacter_exp σ hσ (hInt i) hσY (hCY i)
    rw [he, ← Real.exp_nat_mul, Real.exp_eq_one_iff] at h
    norm_num at h
    exact h
  let L := (regularTrace 𝔸).comp (LinearMap.mulRight ℝ Y)
  have hs : Submodule.span ℝ (Set.range X) ≤ LinearMap.ker L :=
    Submodule.span_le.mpr <| by
      rintro _ ⟨i, rfl⟩
      exact LinearMap.mem_ker.mpr (hTr i)
  by_contra hn
  have hp := hσ Y hn
  change 0 < regularTrace 𝔸 (σ Y * Y) at hp
  rw [hσY] at hp
  exact hp.ne' (LinearMap.mem_ker.mp (hs hY))

end Hull

end Langlands.RealReductive
