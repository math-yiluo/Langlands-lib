import Langlands.Representation.RealReductive.KFiniteAnalytic

/-!
# Elliptic regularity for families of word vectors

Let `π` be a Fréchet representation of `G`, `Y` a basis of `𝔤` and `φ : List (Fin N) → V` a family
of vectors indexed by words in the basis such that, for every `X = ∑ₐ cₐ Yₐ ∈ 𝔤` and every word
`w`, the vector `φ w` has Lie derivative `∑ₐ cₐ φ (a :: w)` along `X` (`HasLieDerivativeFrechet`).
This is what a Harish-Chandra module structure `dπ` provides for `φ w = dπ(Y_{w₀}) ⋯ u`, and what
an intertwining map `T` into the smooth vectors of another representation provides for
`φ w = T (dπ(Y_{w₀}) ⋯ u)`.

If moreover `∑_{j ≤ m} c j • ∑_{i : Fin j → Fin N} φ (squareWord i) = 0` with `c m ≠ 0` (a
polynomial relation for `∑ₐ Yₐ²`), then for every continuous linear functional `F` the coefficient
`s ↦ F (π(exp (s₀ Y₀) ⋯ exp (s_{N-1} Y_{N-1})) φ [])` is real analytic at `0`
(`analyticAt_wordVectorFun_nil`). The proof is that of `analyticAt_chartWordFun_nil` of
`KFiniteAnalytic`, with the word functions of `φ` in place of those of `dπ`.
-/

noncomputable section
set_option autoImplicit false

open Set Filter Topology
open scoped ContDiff TensorProduct

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

namespace RealReductiveGroup

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {π : FrechetRepresentation.{v, w} G}

variable (R π)

/-- The coefficient `s ↦ F (π(P(s)) φ w)` of the word vector `φ w` along the product
`P(s) = exp (s₀ Y₀) ⋯ exp (s_{N-1} Y_{N-1})`. -/
def wordVectorFun {N : ℕ} (Y : Fin N → R.lieAlgebra) (F : π.Space →L[ℂ] ℂ)
    (φ : List (Fin N) → π.Space) (w : List (Fin N)) (s : Fin N → ℝ) : ℂ :=
  F (π.action (R.productChart Y s) (φ w))

variable {R π}

theorem continuous_wordVectorFun {N : ℕ} (Y : Fin N → R.lieAlgebra) (F : π.Space →L[ℂ] ℂ)
    (φ : List (Fin N) → π.Space) (w : List (Fin N)) :
    Continuous (R.wordVectorFun π Y F φ w) := by
  have h : Continuous fun p : G × π.Space => π.action p.1 p.2 := π.continuous_action
  exact F.continuous.comp (h.comp ((R.continuous_productChart Y).prodMk continuous_const))

/-- **Partial derivatives of the word coefficients.** If `φ w` has Lie derivative
`∑ₐ (Y.repr X a) φ (a :: w)` along every `X`, then the `j`-th partial derivative at `s` of the
coefficient of `w` is `∑ₐ chartCoeff Y s j a • (coefficient of a :: w)(s)`. -/
theorem hasDerivAt_wordVectorFun {N : ℕ} (Y : Module.Basis (Fin N) ℝ R.lieAlgebra)
    (F : π.Space →L[ℂ] ℂ) (φ : List (Fin N) → π.Space)
    (hφ : ∀ (X : R.lieAlgebra) (w : List (Fin N)),
      HasLieDerivativeFrechet R π X (φ w) (∑ a, (Y.repr X a : ℂ) • φ (a :: w)))
    (w : List (Fin N)) (s : Fin N → ℝ) (j : Fin N) :
    HasDerivAt (fun t => R.wordVectorFun π Y F φ w (Function.update s j t))
      (∑ a, R.chartCoeff Y s j a • R.wordVectorFun π Y F φ (a :: w) s) (s j) := by
  have h := hφ (R.adjoint (R.chartTail Y s j)⁻¹ (Y j)) w
  have h' := R.hasDerivAt_productChart_update π (⇑Y) s j F h
  have hval : ∑ a, R.chartCoeff Y s j a • R.wordVectorFun π Y F φ (a :: w) s =
      F (π.action (R.productChart Y s)
        (∑ a, (Y.repr (R.adjoint (R.chartTail Y s j)⁻¹ (Y j)) a : ℂ) • φ (a :: w))) := by
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_smul, map_smul, smul_eq_mul, Complex.real_smul]
    rfl
  rw [hval]
  exact h'

theorem contDiff_wordVectorFun {N : ℕ} (Y : Module.Basis (Fin N) ℝ R.lieAlgebra)
    (F : π.Space →L[ℂ] ℂ) (φ : List (Fin N) → π.Space)
    (hφ : ∀ (X : R.lieAlgebra) (w : List (Fin N)),
      HasLieDerivativeFrechet R π X (φ w) (∑ a, (Y.repr X a : ℂ) • φ (a :: w)))
    (w : List (Fin N)) :
    ContDiff ℝ ∞ (R.wordVectorFun π Y F φ w) :=
  Langlands.Analysis.contDiff_of_hasDerivAt_update (c := fun j a s => R.chartCoeff Y s j a)
    (σ := fun w a => a :: w)
    (fun j a => AnalyticOnNhd.contDiff fun s _ => R.analyticAt_chartCoeff Y j a s)
    (fun w => continuous_wordVectorFun (⇑Y) F φ w)
    (fun w j s => hasDerivAt_wordVectorFun Y F φ hφ w s j) w

theorem hasFDerivAt_wordVectorFun {N : ℕ} (Y : Module.Basis (Fin N) ℝ R.lieAlgebra)
    (F : π.Space →L[ℂ] ℂ) (φ : List (Fin N) → π.Space)
    (hφ : ∀ (X : R.lieAlgebra) (w : List (Fin N)),
      HasLieDerivativeFrechet R π X (φ w) (∑ a, (Y.repr X a : ℂ) • φ (a :: w)))
    (w : List (Fin N)) (s : Fin N → ℝ) :
    HasFDerivAt (R.wordVectorFun π Y F φ w)
      (∑ j, (ContinuousLinearMap.proj j : (Fin N → ℝ) →L[ℝ] ℝ).smulRight
        (∑ a, R.chartCoeff Y s j a • R.wordVectorFun π Y F φ (a :: w) s)) s :=
  Langlands.Analysis.hasFDerivAt_of_hasDerivAt_update
    (D := fun j s => ∑ a, R.chartCoeff Y s j a • R.wordVectorFun π Y F φ (a :: w) s)
    (fun j s => hasDerivAt_wordVectorFun Y F φ hφ w s j)
    (fun j => continuous_finsetSum _ fun a _ =>
      (continuous_chartCoeff Y j a).smul (continuous_wordVectorFun (⇑Y) F φ (a :: w))) s

section Euclidean

variable {N : ℕ}

/-- **The words are derivatives along the fields `Vᵢ`.** At every point `x` where the matrix
`J(x)` is invertible, the coefficient of `i :: w` equals the derivative of the coefficient of `w`
along `Vᵢ(x)`. -/
theorem wordVectorFun_cons_eq_fderiv (Y : Module.Basis (Fin N) ℝ R.lieAlgebra)
    (F : π.Space →L[ℂ] ℂ) (φ : List (Fin N) → π.Space)
    (hφ : ∀ (X : R.lieAlgebra) (w : List (Fin N)),
      HasLieDerivativeFrechet R π X (φ w) (∑ a, (Y.repr X a : ℂ) • φ (a :: w)))
    (i : Fin N) (w : List (Fin N)) {x : EuclideanSpace ℝ (Fin N)}
    (hx : IsUnit (R.chartJacobian Y (EuclideanSpace.equiv (Fin N) ℝ x))) :
    (R.wordVectorFun π Y F φ (i :: w) ∘ EuclideanSpace.equiv (Fin N) ℝ) x =
      fderiv ℝ (R.wordVectorFun π Y F φ w ∘ EuclideanSpace.equiv (Fin N) ℝ) x
        (R.chartField Y i x) := by
  set e := EuclideanSpace.equiv (Fin N) ℝ with he
  have hfd := (hasFDerivAt_wordVectorFun Y F φ hφ w (e x)).comp x
    (e : EuclideanSpace ℝ (Fin N) →L[ℝ] (Fin N → ℝ)).hasFDerivAt
  rw [hfd.fderiv, ContinuousLinearMap.comp_apply]
  have hz := chartJacobian_chartField Y hx i
  rw [← he] at hz
  have hz' : ∀ a, ∑ j, R.chartCoeff Y (e x) j a * e (R.chartField Y i x) j =
      (Pi.single i (1 : ℝ) : Fin N → ℝ) a :=
    fun a => by rw [← chartJacobian_apply, hz]
  simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply, Finset.smul_sum,
    smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, mul_comm (e (R.chartField Y i x) _), hz', Pi.single_apply,
    ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, Function.comp_apply]

/-- A polynomial relation among the word vectors of squares gives the same relation among their
coefficients at every point. -/
theorem sum_wordVectorFun_squareWord (Y : Fin N → R.lieAlgebra) (F : π.Space →L[ℂ] ℂ)
    (φ : List (Fin N) → π.Space) (m : ℕ) (c : ℕ → ℂ)
    (hrel : ∑ j ∈ Finset.range (m + 1),
      c j • ∑ i : Fin j → Fin N, φ (Langlands.Analysis.squareWord i) = 0)
    (s : Fin N → ℝ) :
    ∑ j ∈ Finset.range (m + 1),
      c j * ∑ i : Fin j → Fin N,
        R.wordVectorFun π Y F φ (Langlands.Analysis.squareWord i) s = 0 := by
  let L : π.Space →L[ℂ] ℂ := F.comp (π.action (R.productChart Y s))
  have h := congrArg L hrel
  simp only [map_sum, map_smul, smul_eq_mul, map_zero] at h
  exact h

/-- **Elliptic regularity for word vectors.** Let `Y` be a basis of `𝔤` and `φ` a family of word
vectors such that `φ w` has Lie derivative `∑ₐ (Y.repr X a) φ (a :: w)` along every `X ∈ 𝔤`, and
`∑_{j ≤ m} c j • ∑_{i : Fin j → Fin N} φ (squareWord i) = 0` with `c m ≠ 0`. Then for every
continuous complex-linear functional `F`, `s ↦ F (π(P(s)) φ [])` is real analytic at `0`. -/
theorem analyticAt_wordVectorFun_nil (Y : Module.Basis (Fin N) ℝ R.lieAlgebra)
    (F : π.Space →L[ℂ] ℂ) (φ : List (Fin N) → π.Space)
    (hφ : ∀ (X : R.lieAlgebra) (w : List (Fin N)),
      HasLieDerivativeFrechet R π X (φ w) (∑ a, (Y.repr X a : ℂ) • φ (a :: w)))
    {m : ℕ} {c : ℕ → ℂ} (hc : c m ≠ 0)
    (hrel : ∑ j ∈ Finset.range (m + 1),
      c j • ∑ i : Fin j → Fin N, φ (Langlands.Analysis.squareWord i) = 0) :
    AnalyticAt ℝ (R.wordVectorFun π Y F φ [] ∘ EuclideanSpace.equiv (Fin N) ℝ) 0 := by
  set e := EuclideanSpace.equiv (Fin N) ℝ with he
  let S := {x : EuclideanSpace ℝ (Fin N) | IsUnit (R.chartJacobian Y (e x))}
  have hS : IsOpen S :=
    Units.isOpen.preimage ((continuous_chartJacobian Y).comp e.continuous)
  have h0 : (0 : EuclideanSpace ℝ (Fin N)) ∈ S := by
    show IsUnit (R.chartJacobian Y (e 0))
    rw [map_zero, chartJacobian_zero]
    exact isUnit_one
  have hA := Langlands.Analysis.analyticOnNhd_of_squareSum_polynomial hS
    (fun i => analyticOnNhd_chartField Y i) (fun x hx ξ hξ => chartField_span Y hx ξ hξ)
    (fun w => R.wordVectorFun π Y F φ w ∘ e)
    ((contDiff_wordVectorFun Y F φ hφ []).comp e.contDiff).contDiffOn
    (fun i w x hx => wordVectorFun_cons_eq_fderiv Y F φ hφ i w hx) m c hc
    (fun x _ => sum_wordVectorFun_squareWord (⇑Y) F φ m c hrel (e x))
  exact hA 0 h0

end Euclidean

end RealReductiveGroup

end Langlands.RealReductive
