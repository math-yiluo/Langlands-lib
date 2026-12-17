import Langlands.Endoscopy.Real.AngularCharacter
import Langlands.Representation.Archimedean.StandardModule
import Langlands.Endoscopy.GLTwist

/-!
# Angular principal series of `GL_N(ℂ)` and their minimal `U(N)`-type

For integers `m = (m₀, …, m_{N-1})` the unitary characters `z ↦ (z/|z|)^{mᵢ}` of `ℂˣ` induce
the normalized principal series of `GL_N(ℂ)`, realized in the upper triangular model with
right translation (`Langlands.Archimedean.principalSeries`). This file defines these
inducing characters, the compact highest vector `k ↦ ∏ⱼ Δⱼ(k)^{mⱼ - mⱼ₊₁}` on `U(N)`, the
minimal `U(N)`-type it generates, and the involution `θ(g) = J (g*)⁻¹ J⁻¹` with the signed
antidiagonal `J`. It proves the elementary facts about `J`, `θ` and the central character
that the spectral phase uses.
-/

noncomputable section

open scoped Manifold ContDiff Matrix.Norms.Operator

namespace Langlands.Endoscopy.Real

open Langlands.GeneralLinear Langlands.Archimedean Langlands.Shimura.KottwitzDual
  Langlands.BaseChange

-- As in `Langlands.Representation.Archimedean.GeneralLinear`: the charts on units need
-- reduction through the normed-ring instances of matrices.
set_option backward.isDefEq.respectTransparency false

/-! ## Inducing characters and the principal series -/

/-- The angular characters at the diagonal positions `0, …, N - 1`, and the trivial character
past the end. -/
def angularPositionCharacter {N : ℕ} (m : Fin N → ℤ) (i : ℕ) (z : ℂˣ) : ℂ :=
  if h : i < N then angularCharacter (m ⟨i, h⟩) z else 1

theorem angularPositionCharacter_fin {N : ℕ} (m : Fin N → ℤ) (i : Fin N) (z : ℂˣ) :
    angularPositionCharacter m i z = angularCharacter (m i) z := by
  simp [angularPositionCharacter]

/-- The normalized principal series of the angular characters `m`: smooth functions on
`GL_N(ℂ)` with `f(diag(a) u g) = ∏ᵢ (aᵢ/|aᵢ|)^{mᵢ} |aᵢ|_ℂ^{(N-1)/2 - i} f(g)` for `u` upper
unipotent, under right translation. -/
abbrev angularPrincipalSeries (N : ℕ) (m : Fin N → ℤ) :
    Submodule ℂ (Langlands.GeneralLinear N ℂ → ℂ) :=
  principalSeries ℂ N (angularPositionCharacter m)

/-- Right translation `(R(g) f)(x) = f(x g)` on functions on `GL_N(ℂ)`. -/
abbrev rightTranslate {N : ℕ} (g : Langlands.GeneralLinear N ℂ) :
    (Langlands.GeneralLinear N ℂ → ℂ) →ₗ[ℂ] (Langlands.GeneralLinear N ℂ → ℂ) :=
  Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N ℂ) g

@[simp] theorem rightTranslate_apply {N : ℕ} (g : Langlands.GeneralLinear N ℂ)
    (f : Langlands.GeneralLinear N ℂ → ℂ) (x : Langlands.GeneralLinear N ℂ) :
    rightTranslate g f x = f (x * g) := rfl

theorem rightTranslate_mul {N : ℕ} (g h : Langlands.GeneralLinear N ℂ)
    (f : Langlands.GeneralLinear N ℂ → ℂ) :
    rightTranslate (g * h) f = rightTranslate g (rightTranslate h f) := by
  funext x
  simp [mul_assoc]

/-- The principal series is stable under right translation. -/
theorem rightTranslate_mem {N : ℕ} {χ : ℕ → ℂˣ → ℂ} {f : Langlands.GeneralLinear N ℂ → ℂ}
    (hf : f ∈ principalSeries ℂ N χ) (g : Langlands.GeneralLinear N ℂ) :
    rightTranslate g f ∈ principalSeries ℂ N χ := by
  refine ⟨hf.1.comp (contMDiff_mul_right (I := matrixModel ℂ N)), fun a u x => ?_⟩
  change f (_ * (u : Langlands.GeneralLinear N ℂ) * x * g) = _ * f (x * g)
  rw [mul_assoc _ x g]
  exact hf.2 a u (x * g)

/-! ## The compact highest vector and the minimal type -/

/-- The leading principal minor `Δⱼ(k) = det (k_{ab})_{a,b<j}` of size `j` (zero if `j > N`). -/
def leadingMinor {N : ℕ} (j : ℕ) (k : Matrix (Fin N) (Fin N) ℂ) : ℂ :=
  if h : j ≤ N then (k.submatrix (Fin.castLE h) (Fin.castLE h)).det else 0

/-- The exponent of `Δⱼ₊₁` in the compact highest vector: `mⱼ - mⱼ₊₁`, and `m_{N-1}` for the
determinant. -/
def highestExponent {N : ℕ} (m : Fin N → ℤ) (j : Fin N) : ℤ :=
  if h : j.val + 1 < N then m j - m ⟨j.val + 1, h⟩ else m j

/-- The compact highest vector `k ↦ ∏_{j<N} Δⱼ₊₁(k)^{mⱼ - mⱼ₊₁}` with `m_N = 0`. For
`N = 2` it is `k ↦ k₀₀^{m₀ - m₁} det(k)^{m₁}`. -/
def compactHighestVector {N : ℕ} (m : Fin N → ℤ) (k : Matrix (Fin N) (Fin N) ℂ) : ℂ :=
  ∏ j : Fin N, leadingMinor (j.val + 1) k ^ highestExponent m j

/-- `f` is the vector of the principal series whose restriction to `U(N)` is the compact
highest vector. By the Iwasawa decomposition there is at most one such `f`. -/
def IsMinimalTypeVector {N : ℕ} (m : Fin N → ℤ) (f : Langlands.GeneralLinear N ℂ → ℂ) :
    Prop :=
  f ∈ angularPrincipalSeries N m ∧
    ∀ k ∈ unitaryCompact ℂ N, f k = compactHighestVector m (k : Matrix (Fin N) (Fin N) ℂ)

/-- The span of the right `U(N)`-translates of `f`. For the minimal type vector this is the
minimal `U(N)`-type of the principal series. -/
def minimalType {N : ℕ} (f : Langlands.GeneralLinear N ℂ → ℂ) :
    Submodule ℂ (Langlands.GeneralLinear N ℂ → ℂ) :=
  Submodule.span ℂ (Set.range fun k : unitaryCompact ℂ N => rightTranslate (k : _) f)

theorem self_mem_minimalType {N : ℕ} (f : Langlands.GeneralLinear N ℂ → ℂ) :
    f ∈ minimalType f := by
  have h : rightTranslate (((1 : unitaryCompact ℂ N) : Langlands.GeneralLinear N ℂ)) f = f := by
    funext x
    simp
  have hmem : rightTranslate (((1 : unitaryCompact ℂ N) : Langlands.GeneralLinear N ℂ)) f ∈
      minimalType f :=
    Submodule.subset_span ⟨1, rfl⟩
  rwa [h] at hmem

theorem minimalType_le {N : ℕ} {χ : ℕ → ℂˣ → ℂ} {f : Langlands.GeneralLinear N ℂ → ℂ}
    (hf : f ∈ principalSeries ℂ N χ) : minimalType f ≤ principalSeries ℂ N χ := by
  rw [minimalType, Submodule.span_le]
  rintro _ ⟨k, rfl⟩
  exact rightTranslate_mem hf _

/-- The minimal type is stable under right translation by `U(N)`. -/
theorem rightTranslate_mem_minimalType {N : ℕ} {f g : Langlands.GeneralLinear N ℂ → ℂ}
    (hg : g ∈ minimalType f) {k : Langlands.GeneralLinear N ℂ} (hk : k ∈ unitaryCompact ℂ N) :
    rightTranslate k g ∈ minimalType f := by
  induction hg using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨k', rfl⟩ := hx
      rw [← rightTranslate_mul]
      exact Submodule.subset_span ⟨⟨k * k', mul_mem hk k'.2⟩, rfl⟩
  | zero => simp
  | add x y _ _ hx hy => simpa using add_mem hx hy
  | smul a x _ hx => simpa using Submodule.smul_mem _ a hx

/-! ## The signed antidiagonal and the involution `θ` -/

/-- The signed antidiagonal `J`, with `J_{k, N-1-k} = (-1)^k`, in `GL_N(ℂ)`. -/
abbrev signedJ (N : ℕ) : Langlands.GeneralLinear N ℂ := signedAntidiagonalUnit N ℂ

theorem conjAe_mul_self : (Complex.conjAe * Complex.conjAe : ℂ ≃ₐ[ℝ] ℂ) = 1 := by
  ext z
  simp

/-- The involution `θ(g) = J (g*)⁻¹ J⁻¹` of `GL_N(ℂ)`: the Library's `glTwist` for complex
conjugation. -/
def complexTwist (N : ℕ) : Langlands.GeneralLinear N ℂ ≃* Langlands.GeneralLinear N ℂ :=
  glTwist Complex.conjAe N conjAe_mul_self

theorem complexTwist_apply (N : ℕ) (g : Langlands.GeneralLinear N ℂ) :
    complexTwist N g = signedJ N * transposeInv N ℂ (entrywiseAut Complex.conjAe N g) *
      (signedJ N)⁻¹ :=
  rfl

/-- `J` is fixed by `θ`. -/
theorem complexTwist_signedJ (N : ℕ) : complexTwist N (signedJ N) = signedJ N := by
  rw [complexTwist_apply, entrywiseAut_signedAntidiagonal,
    transposeInv_signedAntidiagonalUnit, mul_inv_cancel_right]

theorem complexTwist_signedJ_inv (N : ℕ) :
    complexTwist N (signedJ N)⁻¹ = (signedJ N)⁻¹ := by
  rw [map_inv, complexTwist_signedJ]

/-- On `U(N)` the involution `θ` is conjugation by `J`. -/
theorem complexTwist_of_mem_unitaryCompact {N : ℕ} {k : Langlands.GeneralLinear N ℂ}
    (hk : k ∈ unitaryCompact ℂ N) :
    complexTwist N k = signedJ N * k * (signedJ N)⁻¹ := by
  rw [complexTwist_apply]
  congr 2
  have hu : (k : Matrix (Fin N) (Fin N) ℂ) * star (k : Matrix (Fin N) (Fin N) ℂ) = 1 :=
    Unitary.mul_star_self_of_mem hk
  apply Units.ext
  rw [transposeInv_val]
  have hinv : ((entrywiseAut Complex.conjAe N k)⁻¹ : Langlands.GeneralLinear N ℂ).val =
      (k : Matrix (Fin N) (Fin N) ℂ).transpose := by
    rw [Matrix.GeneralLinearGroup.coe_inv]
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    have h := congrArg (starRingEnd ℂ) (congrFun (congrFun hu i) j)
    simp only [Matrix.mul_apply, Matrix.star_apply, map_sum, map_mul, Complex.star_def,
      Complex.conj_conj, Matrix.one_apply] at h
    change ∑ x, starRingEnd ℂ ((k : Matrix (Fin N) (Fin N) ℂ) i x) *
      (k : Matrix (Fin N) (Fin N) ℂ) j x = (1 : Matrix (Fin N) (Fin N) ℂ) i j
    rw [h, Matrix.one_apply]
    split_ifs <;> simp
  rw [hinv, Matrix.transpose_transpose]

/-- `J` lies in `U(N)`. -/
theorem signedJ_mem_unitaryCompact (N : ℕ) : signedJ N ∈ unitaryCompact ℂ N := by
  rw [mem_unitaryCompact_iff]
  have hstar : star (signedAntidiagonal N ℂ) = (signedAntidiagonal N ℂ).transpose := by
    ext i j
    simp only [Matrix.star_apply, Matrix.transpose_apply, signedAntidiagonal]
    split_ifs <;> simp
  change star (signedAntidiagonal N ℂ) * signedAntidiagonal N ℂ = 1
  rw [hstar, signedAntidiagonal_transpose_mul]

/-! ## The central character -/

/-- The scalar matrix `z · 1` in `GL_N(ℂ)`. -/
def scalarUnit (N : ℕ) (z : ℂˣ) : Langlands.GeneralLinear N ℂ :=
  Iwasawa.diagonalUnits fun _ : Fin N => z

/-- The value `∏ᵢ (z/|z|)^{mᵢ}` of the central character at `z`. -/
def centralValue {N : ℕ} (m : Fin N → ℤ) (z : ℂˣ) : ℂ :=
  ∏ i : Fin N, angularCharacter (m i) z

theorem scalarUnit_mul_comm {N : ℕ} (z : ℂˣ) (x : Langlands.GeneralLinear N ℂ) :
    x * scalarUnit N z = scalarUnit N z * x := by
  apply Units.ext
  change (x : Matrix (Fin N) (Fin N) ℂ) * Matrix.diagonal (fun _ => (z : ℂ)) =
    Matrix.diagonal (fun _ => (z : ℂ)) * (x : Matrix (Fin N) (Fin N) ℂ)
  rw [← Matrix.scalar_apply, (Matrix.scalar_commute _ (fun _ => Commute.all _ _) _).eq]

/-- A central element of modulus one acts on the principal series by the central character. -/
theorem rightTranslate_scalarUnit {N : ℕ} {m : Fin N → ℤ}
    {f : Langlands.GeneralLinear N ℂ → ℂ} (hf : f ∈ angularPrincipalSeries N m) (z : ℂˣ)
    (hz : ‖(z : ℂ)‖ = 1) :
    rightTranslate (scalarUnit N z) f = centralValue m z • f := by
  funext x
  rw [rightTranslate_apply, scalarUnit_mul_comm]
  have h := hf.2 (fun _ => z) 1 x
  rw [OneMemClass.coe_one, mul_one] at h
  change f (scalarUnit N z * x) = _ at h
  rw [h, Pi.smul_apply, smul_eq_mul]
  congr 1
  simp only [principalSeriesCharacter, centralValue, angularPositionCharacter_fin, hz,
    one_pow, Complex.ofReal_one, Complex.one_cpow, mul_one]

/-- `J² = (-1)^{N-1}`. -/
theorem signedJ_mul_self (N : ℕ) :
    signedJ N * signedJ N = scalarUnit N ((-1) ^ (N - 1)) := by
  apply Units.ext
  change signedAntidiagonal N ℂ * signedAntidiagonal N ℂ = _
  rw [signedAntidiagonal_mul_self]
  ext i j
  simp [scalarUnit, Matrix.scalar_apply, Matrix.diagonal_apply]

theorem angularCharacter_neg_one_pow (m : ℤ) (k : ℕ) :
    angularCharacter m ((-1) ^ k) = ((-1 : ℂ) ^ k) ^ m := by
  simp [angularCharacter]

/-- `J²` acts on the principal series by `∏ᵢ ((-1)^{N-1})^{mᵢ}`. -/
theorem rightTranslate_signedJ_sq {N : ℕ} {m : Fin N → ℤ}
    {f : Langlands.GeneralLinear N ℂ → ℂ} (hf : f ∈ angularPrincipalSeries N m) :
    rightTranslate (signedJ N) (rightTranslate (signedJ N) f) =
      centralValue m ((-1) ^ (N - 1)) • f := by
  rw [← rightTranslate_mul, signedJ_mul_self]
  exact rightTranslate_scalarUnit hf _ (by simp)

end Langlands.Endoscopy.Real
