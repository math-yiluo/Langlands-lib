import Langlands.Shimura.PEL.HarrisKottwitzCentreNormalization
import Langlands.Shimura.PEL.HarrisKottwitzCentralizerSign
import Langlands.Shimura.PEL.HarrisRegularEllipticCentralizerVolume

/-! # Translation of Harris real conjugacy classes by the compact centre -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 650000

open NumberField Matrix Polynomial
open scoped Classical

namespace Langlands.Shimura.KottwitzReal

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
    [Field F] [NumberField F] [IsTotallyComplex F] [Algebra E F]
    [Algebra.IsQuadraticExtension E F] [Ring A] [Algebra E A] [Algebra F A]
    [IsScalarTower E F A] [Algebra ℚ A] [IsScalarTower ℚ E A]
    {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
    {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "Z₁" => (Subgroup.center G ⊓ normOne σ : Subgroup G)
local notation "I" => E →+* ℝ
local notation "M" => Matrix (Fin n) (Fin n) ℂ

/-- The scalar by which a compact central element acts in the given real matrix chart. -/
def centreMatrixScalar (z : Z₁) (τ : I) : ℂ :=
  let i : Fin n := ⟨0, Nat.zero_lt_of_lt D.rank_gt_one⟩
  pointMatrices D C z.val τ i i

theorem pointMatrices_centreNormOne (z : Z₁) (τ : I) :
    pointMatrices D C z.val τ = Matrix.scalar (Fin n) (centreMatrixScalar D C z τ) := by
  have hz : pointMatrices D C z.val τ ∈ Set.range (Matrix.scalar (Fin n)) := by
    rw [← Matrix.center_eq_range]
    apply Semigroup.mem_center_iff.mpr
    intro x
    let e := D.realMatrixEquiv C
    let y := e.symm (fun _ => x)
    have he := (realElement_commute_of_mem_center D C ⟨z.val, z.property.1⟩ y).map e
    have hx := congrFun he.eq τ
    simp only [Pi.mul_apply, y, AlgEquiv.apply_symm_apply] at hx
    exact hx.symm
  obtain ⟨c, hc⟩ := hz
  have he : centreMatrixScalar D C z τ = c := by
    unfold centreMatrixScalar
    rw [← hc]
    simp [Matrix.scalar_apply]
  rw [he, hc]

private theorem normSq_centreMatrixScalar_eq_multiplier (z : Z₁) (τ : I) :
    Complex.normSq (centreMatrixScalar D C z τ) = (multiplier σ z.val : ℝ) := by
  have h := congrFun (pointMatrices_similitude D C z.val) τ
  change pointMatrices D C z.val τ * signatureAdjoint n
    (if τ = C.distinguished then n - 1 else n) (pointMatrices D C z.val τ) =
      algebraMap ℝ M (multiplier σ z.val : ℝ) at h
  rw [pointMatrices_centreNormOne D C z τ, Matrix.scalar_apply,
    signatureAdjoint_diagonal, Matrix.diagonal_mul_diagonal] at h
  let i : Fin n := ⟨0, Nat.zero_lt_of_lt D.rank_gt_one⟩
  have hi := congrArg (fun x : M => x i i) h
  exact Complex.ofReal_injective (by
    simpa only [Matrix.diagonal_apply_eq, Complex.star_def, Complex.mul_conj,
      Matrix.algebraMap_matrix_apply, ite_true, Complex.coe_algebraMap] using hi)

include C in
theorem multiplier_centreNormOne (z : Z₁) : multiplier σ z.val = 1 := by
  apply Units.ext
  have hν : (multiplier σ z.val) ^ 2 = 1 := z.property.2
  have hs : (multiplier σ z.val : ℝ) ^ 2 = 1 := by
    simpa only [Units.val_pow_eq_pow_val, Units.val_one] using
      congrArg (fun r : ℝˣ => (r : ℝ)) hν
  have hpos : 0 ≤ (multiplier σ z.val : ℝ) := by
    rw [← normSq_centreMatrixScalar_eq_multiplier D C z C.distinguished]
    exact Complex.normSq_nonneg _
  exact (sq_eq_one_iff.mp hs).resolve_right (by linarith)

theorem normSq_centreMatrixScalar (z : Z₁) (τ : I) :
    Complex.normSq (centreMatrixScalar D C z τ) = 1 := by
  rw [normSq_centreMatrixScalar_eq_multiplier D C z τ, multiplier_centreNormOne D C z]
  rfl

theorem centreMatrixScalar_ne_zero (z : Z₁) (τ : I) : centreMatrixScalar D C z τ ≠ 0 := by
  intro h
  have := normSq_centreMatrixScalar D C z τ
  rw [h, map_zero] at this
  exact zero_ne_one this

theorem pointMatrices_centreNormOne_mul (z : Z₁) (γ : G) (τ : I) :
    pointMatrices D C (z.val * γ) τ = centreMatrixScalar D C z τ • pointMatrices D C γ τ := by
  rw [pointMatrices_mul, Pi.mul_apply, pointMatrices_centreNormOne D C z τ,
    Matrix.scalar_apply, ← Matrix.smul_eq_diagonal_mul]

theorem isSemisimple_centreNormOne_mul (z : Z₁) {γ : G} (hγ : IsSemisimple D C γ) :
    IsSemisimple D C (z.val * γ) := by
  intro τ
  rw [pointMatrices_centreNormOne_mul D C z γ τ]
  change Module.End.IsSemisimple (Matrix.toLinAlgEquiv'
    (centreMatrixScalar D C z τ • pointMatrices D C γ τ) : Module.End ℂ (Fin n → ℂ))
  rw [map_smul]
  exact Module.End.IsSemisimple_smul _ (hγ τ)

theorem charpoly_centreNormOne_mul (z : Z₁) (γ : G) (τ : I) :
    (pointMatrices D C (z.val * γ) τ).charpoly =
      (pointMatrices D C γ τ).charpoly.scaleRoots (centreMatrixScalar D C z τ) := by
  rw [pointMatrices_centreNormOne_mul D C z γ τ]
  exact Langlands.BaseChange.AuxiliaryTransfer.charpoly_smul_eq_scaleRoots
    (centreMatrixScalar_ne_zero D C z τ) (pointMatrices D C γ τ)

private theorem roots_centreNormOne_mul (z : Z₁) (γ : G) (τ : I) :
    (pointMatrices D C (z.val * γ) τ).charpoly.roots =
      (pointMatrices D C γ τ).charpoly.roots.map (centreMatrixScalar D C z τ * ·) := by
  rw [charpoly_centreNormOne_mul D C z γ τ,
    Polynomial.roots_scaleRoots _ (centreMatrixScalar_ne_zero D C z τ).isUnit]

private theorem normSq_mul_centreMatrixScalar (z : Z₁) (τ : I) (a : ℂ) :
    Complex.normSq (centreMatrixScalar D C z τ * a) = Complex.normSq a := by
  rw [Complex.normSq_mul, normSq_centreMatrixScalar D C z τ, one_mul]

theorem isElliptic_centreNormOne_mul_iff (z : Z₁) (γ : G) :
    IsElliptic D C (z.val * γ) ↔ IsElliptic D C γ := by
  unfold IsElliptic
  simp only [roots_centreNormOne_mul D C z γ, map_mul, multiplier_centreNormOne D C z, one_mul]
  constructor
  · intro h τ a ha
    have he := h τ _ (Multiset.mem_map.mpr ⟨a, ha, rfl⟩)
    rwa [normSq_mul_centreMatrixScalar D C z τ] at he
  · intro h τ a ha
    obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp ha
    rw [normSq_mul_centreMatrixScalar D C z τ]
    exact h τ b hb

private theorem sum_roots_centreNormOne_mul (z : Z₁) (γ : G)
    (f g : I → ℂ → ℕ)
    (h : ∀ τ a, f τ (centreMatrixScalar D C z τ * a) = g τ a) :
    (∑ τ : I, ∑ a ∈ (pointMatrices D C (z.val * γ) τ).charpoly.roots.toFinset, f τ a) =
      ∑ τ : I, ∑ a ∈ (pointMatrices D C γ τ).charpoly.roots.toFinset, g τ a := by
  apply Finset.sum_congr rfl
  intro τ _
  let e : ℂ ↪ ℂ :=
    ⟨(centreMatrixScalar D C z τ * ·), mul_right_injective₀ (centreMatrixScalar_ne_zero D C z τ)⟩
  rw [roots_centreNormOne_mul D C z γ τ]
  change (∑ a ∈ ((pointMatrices D C γ τ).charpoly.roots.map e).toFinset, f τ a) = _
  rw [← Finset.map_toFinset, Finset.sum_map]
  exact Finset.sum_congr rfl fun a _ => h τ a

private theorem sum_fixed_roots_centreNormOne_mul (z : Z₁) (γ : G) (f : ℕ → ℕ) :
    (∑ τ : I, ∑ a ∈ (pointMatrices D C (z.val * γ) τ).charpoly.roots.toFinset,
      if Complex.normSq a = (multiplier σ (z.val * γ) : ℝ) then
        f ((pointMatrices D C (z.val * γ) τ).charpoly.rootMultiplicity a) else 0) =
    ∑ τ : I, ∑ a ∈ (pointMatrices D C γ τ).charpoly.roots.toFinset,
      if Complex.normSq a = (multiplier σ γ : ℝ) then
        f ((pointMatrices D C γ τ).charpoly.rootMultiplicity a) else 0 := by
  apply sum_roots_centreNormOne_mul D C z γ
  intro τ a
  rw [normSq_mul_centreMatrixScalar D C z τ, map_mul, multiplier_centreNormOne D C z, one_mul,
    charpoly_centreNormOne_mul D C z γ τ,
    Polynomial.rootMultiplicity_scaleRoots _ (centreMatrixScalar_ne_zero D C z τ).isUnit.isRegular.left]

theorem compactFormSign_centreNormOne_mul (z : Z₁) (γ : G) :
    compactFormSign D C (z.val * γ) = compactFormSign D C γ :=
  congrArg ((-1 : ℂ) ^ ·)
    (sum_fixed_roots_centreNormOne_mul D C z γ (fun k => (k / 2) * (k - k / 2)))

theorem centralizerSign_centreNormOne_mul (z : Z₁) (γ : G) :
    centralizerSign D C (z.val * γ) = centralizerSign D C γ := by
  let contribution (g : G) (τ : I) (a : ℂ) : ℕ :=
    if Complex.normSq a = (multiplier σ g : ℝ) then
      if ∃ v : Fin n → ℂ, pointMatrices D C g τ *ᵥ v = a • v ∧
        (dotProduct (star v)
          ((signatureMatrix n (if τ = C.distinguished then n - 1 else n)) *ᵥ v)).re < 0
      then (pointMatrices D C g τ).charpoly.rootMultiplicity a - 1 else 0
    else 0
  have h : (∑ τ : I, ∑ a ∈ (pointMatrices D C (z.val * γ) τ).charpoly.roots.toFinset,
      contribution (z.val * γ) τ a) =
      ∑ τ : I, ∑ a ∈ (pointMatrices D C γ τ).charpoly.roots.toFinset, contribution γ τ a := by
    apply sum_roots_centreNormOne_mul D C z γ
    intro τ a
    unfold contribution
    have he : ∀ v : Fin n → ℂ, pointMatrices D C (z.val * γ) τ *ᵥ v =
        (centreMatrixScalar D C z τ * a) • v ↔ pointMatrices D C γ τ *ᵥ v = a • v := by
      intro v
      rw [pointMatrices_centreNormOne_mul D C z γ τ, Matrix.smul_mulVec, mul_smul]
      exact (smul_right_injective _ (centreMatrixScalar_ne_zero D C z τ)).eq_iff
    simp only [he]
    rw [normSq_mul_centreMatrixScalar D C z τ, map_mul, multiplier_centreNormOne D C z,
      one_mul, charpoly_centreNormOne_mul D C z γ τ,
      Polynomial.rootMultiplicity_scaleRoots _ (centreMatrixScalar_ne_zero D C z τ).isUnit.isRegular.left]
  exact congrArg ((-1 : ℂ) ^ ·)
    (congrArg₂ Nat.add
      (sum_fixed_roots_centreNormOne_mul D C z γ (fun k => (k / 2) * (k - k / 2))) h)

end Langlands.Shimura.KottwitzReal
