import Langlands.Endoscopy.Real.CompactTypeScalar
import Langlands.LocalFactor.ArchimedeanScaling

/-!
# Jacquet integrals on the angular principal series of `GL_{n+1}(ℂ)`

The Whittaker functional of the angular principal series is the Jacquet integral
`f ↦ ∫ f(J u) ψ̄(u) du` over the upper unipotent group. Here `J` is the signed antidiagonal and
`ψ(u) = ψ_ℂ(u₀₁ + ⋯ + u_{n-1,n})`. On the tempered axis the integral is not absolutely
convergent. This file therefore defines it through the standard section `f_s` and the entire
continuation in `s` from the cone of absolute convergence. It proves that the continuation is
unique, so the value at `s = 0` is well defined. It also states the analytic input as a
target: the continuation exists, and its value is a Whittaker functional.
-/

noncomputable section

namespace Langlands.Endoscopy.Real

open Langlands.Archimedean Langlands.Endoscopy Langlands.HarmonicAnalysis Whittaker MeasureTheory
  Filter Topology

/-! ## Coordinates on the upper unipotent group -/

/-- Positions strictly above the diagonal. -/
abbrev UpperIndex (N : ℕ) := {p : Fin N × Fin N // p.1 < p.2}

/-- The upper unipotent matrix with entries `x` above the diagonal. -/
def unipotentMatrix {N : ℕ} (x : UpperIndex N → ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  fun i j => if h : i < j then x ⟨(i, j), h⟩ else if i = j then 1 else 0

theorem unipotentMatrix_isUpperTriangular {N : ℕ} (x : UpperIndex N → ℂ) :
    (unipotentMatrix x).IsUpperTriangular := by
  intro i j hji
  change j < i at hji
  simp [unipotentMatrix, not_lt.mpr hji.le, ne_of_gt hji]

theorem unipotentMatrix_det {N : ℕ} (x : UpperIndex N → ℂ) : (unipotentMatrix x).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular (unipotentMatrix_isUpperTriangular x)]
  exact Finset.prod_eq_one fun i _ => by simp [unipotentMatrix]

/-- The upper unipotent element with coordinates `x`. -/
def unipotentOf {N : ℕ} (x : UpperIndex N → ℂ) : Langlands.GeneralLinear N ℂ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (unipotentMatrix x)
    (by rw [unipotentMatrix_det]; exact one_ne_zero)

theorem unipotentOf_val {N : ℕ} (x : UpperIndex N → ℂ) :
    (unipotentOf x : Matrix (Fin N) (Fin N) ℂ) = unipotentMatrix x :=
  rfl

theorem unipotentOf_mem {N : ℕ} (x : UpperIndex N → ℂ) :
    unipotentOf x ∈ GeneralLinear.upperUnipotent N ℂ :=
  ⟨unipotentMatrix_isUpperTriangular x, fun i => by
    change unipotentMatrix x i i = 1
    simp [unipotentMatrix]⟩

/-- The generic character `ψ(x₀₁ + x₁₂ + ⋯ + x_{n-1,n})` at the unipotent element with
coordinates `x`: the Library's `standardCharacter`. -/
def unipotentCharacter (ψ : UnitaryAdditiveCharacter ℂ) {n : ℕ}
    (x : UpperIndex (n + 1) → ℂ) : ℂ :=
  (standardCharacter ψ n ⟨unipotentOf x, unipotentOf_mem x⟩ : ℂ)

/-! ## The standard section -/

/-- The trailing principal minor of size `j`: the determinant of the last `j` rows and columns
(zero if `j > N`). -/
def trailingMinor {N : ℕ} (j : ℕ) (A : Matrix (Fin N) (Fin N) ℂ) : ℂ :=
  if h : j ≤ N then
    (A.submatrix (fun i => Fin.rev (Fin.castLE h i)) (fun i => Fin.rev (Fin.castLE h i))).det
  else 0

/-- The trailing Gram minor of `g g*`. For `g = diag(a) u k` with `u` upper unipotent and
`k ∈ U(N)` it equals `|a_{N-j}|² ⋯ |a_{N-1}|²`. -/
def trailingHeight {N : ℕ} (j : ℕ) (g : Langlands.GeneralLinear N ℂ) : ℝ :=
  (trailingMinor j ((g : Matrix (Fin N) (Fin N) ℂ) * star (g : Matrix (Fin N) (Fin N) ℂ))).re

/-- The normalized absolute value `|aᵢ|_ℂ = |aᵢ|²` of the `i`-th Iwasawa diagonal entry. -/
def diagonalModulus {N : ℕ} (i : Fin N) (g : Langlands.GeneralLinear N ℂ) : ℝ :=
  trailingHeight (N - i) g / trailingHeight (N - 1 - i) g

/-- The standard (flat) section through `f`: `f_s(g) = f(g) ∏ᵢ |aᵢ(g)|_ℂ^{sᵢ}`. It agrees with
`f` on `U(N)` and lies in the principal series of the characters `(z/|z|)^{mᵢ} |z|_ℂ^{sᵢ}`. -/
def standardSection {N : ℕ} (f : Langlands.GeneralLinear N ℂ → ℂ) (s : Fin N → ℂ)
    (g : Langlands.GeneralLinear N ℂ) : ℂ :=
  f g * ∏ i : Fin N, ((diagonalModulus i g : ℝ) : ℂ) ^ s i

/-! ## The Jacquet integral and its continuation -/

/-- The Jacquet integrand `x ↦ f_s(J u(x)) ψ̄(u(x))`. -/
def jacquetIntegrand (ψ : UnitaryAdditiveCharacter ℂ) {n : ℕ}
    (f : Langlands.GeneralLinear (n + 1) ℂ → ℂ) (s : Fin (n + 1) → ℂ)
    (x : UpperIndex (n + 1) → ℂ) : ℂ :=
  standardSection f s (signedJ (n + 1) * unipotentOf x) * starRingEnd ℂ (unipotentCharacter ψ x)

/-- The Jacquet integral `∫ f_s(J u(x)) ψ̄(u(x)) dx`, for the product of Lebesgue measures on
the coordinates above the diagonal. -/
def jacquetIntegral (ψ : UnitaryAdditiveCharacter ℂ) {n : ℕ}
    (f : Langlands.GeneralLinear (n + 1) ℂ → ℂ) (s : Fin (n + 1) → ℂ) : ℂ :=
  ∫ x, jacquetIntegrand ψ f s x

/-- The cone `Re(sᵢ - sⱼ) > 0` for `i < j`, where the Jacquet integral converges
absolutely. -/
def jacquetCone (N : ℕ) : Set (Fin N → ℂ) :=
  {s | ∀ i j, i < j → 0 < (s i - s j).re}

/-- `F` is an entire (analytic on all of `ℂ^{n+1}`) continuation of the Jacquet integral of `f`
from the cone. -/
def IsJacquetContinuation (ψ : UnitaryAdditiveCharacter ℂ) {n : ℕ}
    (f : Langlands.GeneralLinear (n + 1) ℂ → ℂ) (F : (Fin (n + 1) → ℂ) → ℂ) : Prop :=
  AnalyticOnNhd ℂ F Set.univ ∧ ∀ s ∈ jacquetCone (n + 1), F s = jacquetIntegral ψ f s

/-- The Jacquet functional: the value at `s = 0` of the entire continuation of the Jacquet
integral, and `0` when there is none. By `IsJacquetContinuation.unique` the value does not
depend on the continuation. -/
def jacquetFunctional (ψ : UnitaryAdditiveCharacter ℂ) {n : ℕ}
    (f : Langlands.GeneralLinear (n + 1) ℂ → ℂ) : ℂ := by
  classical
  exact if h : ∃ F, IsJacquetContinuation ψ f F then h.choose 0 else 0

theorem isOpen_jacquetCone (N : ℕ) : IsOpen (jacquetCone N) := by
  have h : jacquetCone N = ⋂ i : Fin N, ⋂ j : Fin N, {s : Fin N → ℂ | i < j → 0 < (s i - s j).re} := by
    ext s
    simp [jacquetCone]
  rw [h]
  refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
  by_cases hij : i < j
  · simp only [hij, true_implies]
    exact isOpen_lt continuous_const
      (Complex.continuous_re.comp ((continuous_apply i).sub (continuous_apply j)))
  · simp [hij]

theorem jacquetCone_nonempty (N : ℕ) : (jacquetCone N).Nonempty := by
  refine ⟨fun i => -((i : ℕ) : ℂ), fun i j hij => ?_⟩
  have h : ((i : ℕ) : ℝ) < ((j : ℕ) : ℝ) := by exact_mod_cast hij
  simp only [Complex.sub_re, Complex.neg_re, Complex.natCast_re]
  linarith

/-- Two entire continuations of the same Jacquet integral agree. -/
theorem IsJacquetContinuation.unique {ψ : UnitaryAdditiveCharacter ℂ} {n : ℕ}
    {f : Langlands.GeneralLinear (n + 1) ℂ → ℂ} {F G : (Fin (n + 1) → ℂ) → ℂ}
    (hF : IsJacquetContinuation ψ f F) (hG : IsJacquetContinuation ψ f G) : F = G := by
  obtain ⟨s₀, hs₀⟩ := jacquetCone_nonempty (n + 1)
  have hev : F =ᶠ[𝓝 s₀] G :=
    Filter.eventually_of_mem ((isOpen_jacquetCone (n + 1)).mem_nhds hs₀)
      fun s hs => (hF.2 s hs).trans (hG.2 s hs).symm
  funext s
  exact hF.1.eqOn_of_preconnected_of_eventuallyEq hG.1 isPreconnected_univ (Set.mem_univ s₀)
    hev (Set.mem_univ s)

/-- The Jacquet functional is the value at `0` of any entire continuation. -/
theorem jacquetFunctional_eq {ψ : UnitaryAdditiveCharacter ℂ} {n : ℕ}
    {f : Langlands.GeneralLinear (n + 1) ℂ → ℂ} {F : (Fin (n + 1) → ℂ) → ℂ}
    (hF : IsJacquetContinuation ψ f F) : jacquetFunctional ψ f = F 0 := by
  unfold jacquetFunctional
  split_ifs with h
  · exact congrFun (h.choose_spec.unique hF) 0
  · exact absurd ⟨F, hF⟩ h

/-! ## Analytic input -/

/-- The standard additive character `ψ_ℂ(z) = exp(2πi (z + z̄))` of `ℂ`. -/
abbrev psiC : UnitaryAdditiveCharacter ℂ :=
  Langlands.LocalFactor.Archimedean.complexStandardCharacter

/-- A functional on the angular principal series is the Jacquet functional. -/
def IsJacquetFunctional {n : ℕ} {m : Fin (n + 1) → ℤ}
    (ℓ : glFunctionals psiC n (angularRepresentation (n + 1) m)) : Prop :=
  ∀ v : angularPrincipalSeries (n + 1) m, ℓ.val v = jacquetFunctional psiC (v : Langlands.GeneralLinear (n + 1) ℂ → ℂ)

/-- Analytic input (Jacquet; Wallach, *Real reductive groups II*, §15.4). For every vector of
the angular principal series, the following hold:

* the Jacquet integrand is integrable on the cone;
* the integral has an entire continuation;
* its value at `s = 0` is a linear `ψ`-Whittaker functional.
-/
def JacquetFunctionalStatement : Prop :=
  ∀ (n : ℕ) (m : Fin (n + 1) → ℤ),
    (∀ f ∈ angularPrincipalSeries (n + 1) m,
      (∀ s ∈ jacquetCone (n + 1), Integrable (jacquetIntegrand psiC f s)) ∧
        ∃ F, IsJacquetContinuation psiC f F) ∧
    ∃ ℓ : glFunctionals psiC n (angularRepresentation (n + 1) m), IsJacquetFunctional ℓ

end Langlands.Endoscopy.Real
