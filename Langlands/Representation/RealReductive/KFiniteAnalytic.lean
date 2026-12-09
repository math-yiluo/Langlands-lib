import Langlands.Representation.RealReductive.KFiniteLaplacian
import Langlands.Representation.RealReductive.ProductExpChart
import Langlands.Analysis.ContinuousPartials
import Langlands.Analysis.VectorFieldWordAnalyticity

/-! # Matrix coefficients of vectors of the Harish-Chandra module are real analytic -/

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
  {ρ : Representation ℂ R.maximalCompact (harishChandraSpace R π)}
  {dπ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R π)}

/-- For a Harish-Chandra module structure `(ρ, dπ)` on the Harish-Chandra space of `π` (its smooth
`K`-finite vectors), `dπ(1 ⊗ X) x` is the Lie derivative of `x` along `X` in the sense of
`HasLieDerivativeFrechet`, for every `x` in the Harish-Chandra space. -/
theorem hasLieDerivativeFrechet_dπ (hHC : IsHarishChandraModuleOf R π ρ dπ)
    (X : R.lieAlgebra) (x : harishChandraSpace R π) :
    HasLieDerivativeFrechet R π X (x : π.Space) (dπ ((1 : ℂ) ⊗ₜ[ℝ] X) x : π.Space) := by
  rw [hHC.2.1 X x]
  have hsm : (x : π.Space) ∈ smoothVectorsFrechet R π := x.2.2
  rw [mem_smoothVectorsFrechet_iff] at hsm
  have hd := (hsm []).1 X
  rwa [iteratedLieDerivativeFrechet_cons, iteratedLieDerivativeFrechet_nil] at hd

/-- `dπ` of a real linear combination. -/
theorem dπ_one_tmul_sum {V : Type*} [AddCommGroup V] [Module ℂ V]
    (dπ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V) {N : ℕ} (c : Fin N → ℝ)
    (Y : Fin N → R.lieAlgebra) :
    dπ ((1 : ℂ) ⊗ₜ[ℝ] ∑ a, c a • Y a) = ∑ a, (c a : ℂ) • dπ ((1 : ℂ) ⊗ₜ[ℝ] Y a) := by
  rw [TensorProduct.tmul_sum, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [R.one_tmul_smul, map_smul]

variable (R π dπ)

/-- The matrix coefficient `s ↦ F (π(P(s)) dπ(Y_{w₀}) ⋯ dπ(Y_{w_{k-1}}) u)` along the product
`P(s) = exp (s₀ Y₀) ⋯ exp (s_{N-1} Y_{N-1})`. -/
def chartWordFun {N : ℕ} (Y : Fin N → R.lieAlgebra) (F : π.Space →L[ℂ] ℂ)
    (u : harishChandraSpace R π) (w : List (Fin N)) (s : Fin N → ℝ) : ℂ :=
  F (π.action (R.productChart Y s)
    (((w.map fun a => dπ ((1 : ℂ) ⊗ₜ[ℝ] Y a)).prod u : harishChandraSpace R π) : π.Space))

variable {R π dπ}

theorem chartWordFun_cons {N : ℕ} (Y : Fin N → R.lieAlgebra) (F : π.Space →L[ℂ] ℂ)
    (u : harishChandraSpace R π) (a : Fin N) (w : List (Fin N)) (s : Fin N → ℝ) :
    chartWordFun R π dπ Y F u (a :: w) s =
      F (π.action (R.productChart Y s) (dπ ((1 : ℂ) ⊗ₜ[ℝ] Y a)
        ((w.map fun a => dπ ((1 : ℂ) ⊗ₜ[ℝ] Y a)).prod u) : π.Space)) := by
  simp only [chartWordFun, List.map_cons, List.prod_cons, Module.End.mul_apply]

theorem continuous_chartWordFun {N : ℕ} (Y : Fin N → R.lieAlgebra) (F : π.Space →L[ℂ] ℂ)
    (u : harishChandraSpace R π) (w : List (Fin N)) :
    Continuous (chartWordFun R π dπ Y F u w) := by
  have h : Continuous fun p : G × π.Space => π.action p.1 p.2 := π.continuous_action
  exact F.continuous.comp (h.comp ((R.continuous_productChart Y).prodMk continuous_const))

/-- **Partial derivatives of the chart coefficients.** For a Harish-Chandra module structure
`(ρ, dπ)` on the Harish-Chandra space of `π` (its smooth `K`-finite vectors) and a basis `Y` of
`𝔤`, the `j`-th partial derivative at `s` of the word function of `w` is
`∑ₐ chartCoeff Y s j a • (word function of a :: w)(s)`. -/
theorem hasDerivAt_chartWordFun (hHC : IsHarishChandraModuleOf R π ρ dπ) {N : ℕ}
    (Y : Module.Basis (Fin N) ℝ R.lieAlgebra) (F : π.Space →L[ℂ] ℂ)
    (u : harishChandraSpace R π) (w : List (Fin N)) (s : Fin N → ℝ) (j : Fin N) :
    HasDerivAt (fun t => chartWordFun R π dπ Y F u w (Function.update s j t))
      (∑ a, R.chartCoeff Y s j a • chartWordFun R π dπ Y F u (a :: w) s) (s j) := by
  set v := (w.map fun a => dπ ((1 : ℂ) ⊗ₜ[ℝ] Y a)).prod u
  have h := hasLieDerivativeFrechet_dπ hHC (R.adjoint (R.chartTail Y s j)⁻¹ (Y j)) v
  have h' := R.hasDerivAt_productChart_update π (⇑Y) s j F h
  have hval : ∑ a, R.chartCoeff Y s j a • chartWordFun R π dπ Y F u (a :: w) s =
      F (π.action (R.productChart Y s)
        (dπ ((1 : ℂ) ⊗ₜ[ℝ] R.adjoint (R.chartTail Y s j)⁻¹ (Y j)) v : π.Space)) := by
    rw [adjoint_chartTail_eq_sum, dπ_one_tmul_sum, LinearMap.sum_apply, Submodule.coe_sum,
      map_sum, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [LinearMap.smul_apply, Submodule.coe_smul, map_smul, map_smul, chartWordFun_cons,
      Complex.real_smul, smul_eq_mul]
  rw [hval]
  exact h'

theorem contDiff_chartWordFun (hHC : IsHarishChandraModuleOf R π ρ dπ) {N : ℕ}
    (Y : Module.Basis (Fin N) ℝ R.lieAlgebra) (F : π.Space →L[ℂ] ℂ)
    (u : harishChandraSpace R π) (w : List (Fin N)) :
    ContDiff ℝ ∞ (chartWordFun R π dπ Y F u w) :=
  Langlands.Analysis.contDiff_of_hasDerivAt_update (c := fun j a s => R.chartCoeff Y s j a)
    (σ := fun w a => a :: w)
    (fun j a => AnalyticOnNhd.contDiff fun s _ => R.analyticAt_chartCoeff Y j a s)
    (fun w => continuous_chartWordFun (⇑Y) F u w)
    (fun w j s => hasDerivAt_chartWordFun hHC Y F u w s j) w

theorem continuous_chartCoeff {N : ℕ} (Y : Module.Basis (Fin N) ℝ R.lieAlgebra) (j a : Fin N) :
    Continuous fun s => R.chartCoeff Y s j a :=
  continuous_iff_continuousAt.2 fun s => (R.analyticAt_chartCoeff Y j a s).continuousAt

theorem hasFDerivAt_chartWordFun (hHC : IsHarishChandraModuleOf R π ρ dπ) {N : ℕ}
    (Y : Module.Basis (Fin N) ℝ R.lieAlgebra) (F : π.Space →L[ℂ] ℂ)
    (u : harishChandraSpace R π) (w : List (Fin N)) (s : Fin N → ℝ) :
    HasFDerivAt (chartWordFun R π dπ Y F u w)
      (∑ j, (ContinuousLinearMap.proj j : (Fin N → ℝ) →L[ℝ] ℝ).smulRight
        (∑ a, R.chartCoeff Y s j a • chartWordFun R π dπ Y F u (a :: w) s)) s :=
  Langlands.Analysis.hasFDerivAt_of_hasDerivAt_update
    (D := fun j s => ∑ a, R.chartCoeff Y s j a • chartWordFun R π dπ Y F u (a :: w) s)
    (fun j s => hasDerivAt_chartWordFun hHC Y F u w s j)
    (fun j => continuous_finsetSum _ fun a _ =>
      (continuous_chartCoeff Y j a).smul (continuous_chartWordFun (⇑Y) F u (a :: w))) s

section Euclidean

variable {N : ℕ}

variable (R) in
/-- The coefficients `chartCoeff` as an operator on `ℝᴺ`:
`v ↦ (a ↦ ∑ⱼ chartCoeff Y s j a * v j)`. -/
def chartJacobian (Y : Module.Basis (Fin N) ℝ R.lieAlgebra) (s : Fin N → ℝ) :
    (Fin N → ℝ) →L[ℝ] (Fin N → ℝ) :=
  ∑ j, ∑ a, R.chartCoeff Y s j a •
    (ContinuousLinearMap.proj j : (Fin N → ℝ) →L[ℝ] ℝ).smulRight (Pi.single a (1 : ℝ))

theorem chartJacobian_apply (Y : Module.Basis (Fin N) ℝ R.lieAlgebra) (s v : Fin N → ℝ)
    (a : Fin N) : R.chartJacobian Y s v a = ∑ j, R.chartCoeff Y s j a * v j := by
  simp [chartJacobian, Pi.single_apply, mul_comm]

theorem chartJacobian_zero (Y : Module.Basis (Fin N) ℝ R.lieAlgebra) :
    R.chartJacobian Y 0 = 1 := by
  refine ContinuousLinearMap.ext fun v => funext fun a => ?_
  rw [chartJacobian_apply, one_apply_eq_self]
  simp [chartCoeff_zero]

theorem analyticAt_chartJacobian (Y : Module.Basis (Fin N) ℝ R.lieAlgebra) (s : Fin N → ℝ) :
    AnalyticAt ℝ (R.chartJacobian Y) s := by
  have h : ∀ (j a : Fin N), AnalyticAt ℝ (fun s => R.chartCoeff Y s j a •
      (ContinuousLinearMap.proj j : (Fin N → ℝ) →L[ℝ] ℝ).smulRight
        (Pi.single a (1 : ℝ) : Fin N → ℝ)) s :=
    fun j a => (R.analyticAt_chartCoeff Y j a s).fun_smul analyticAt_const
  have h' := Finset.analyticAt_fun_sum Finset.univ fun j _ =>
    Finset.analyticAt_fun_sum Finset.univ fun a _ => h j a
  unfold chartJacobian
  exact h'

theorem continuous_chartJacobian (Y : Module.Basis (Fin N) ℝ R.lieAlgebra) :
    Continuous (R.chartJacobian Y) :=
  continuous_iff_continuousAt.2 fun s => (analyticAt_chartJacobian Y s).continuousAt

variable (R) in
/-- The vector fields `Vᵢ(x) = J(x)⁻¹ eᵢ` in Euclidean coordinates. -/
def chartField (Y : Module.Basis (Fin N) ℝ R.lieAlgebra) (i : Fin N)
    (x : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  (EuclideanSpace.equiv (Fin N) ℝ).symm
    (Ring.inverse (R.chartJacobian Y (EuclideanSpace.equiv (Fin N) ℝ x)) (Pi.single i 1))

theorem analyticOnNhd_chartField (Y : Module.Basis (Fin N) ℝ R.lieAlgebra) (i : Fin N) :
    AnalyticOnNhd ℝ (R.chartField Y i)
      {x | IsUnit (R.chartJacobian Y (EuclideanSpace.equiv (Fin N) ℝ x))} := by
  intro x hx
  obtain ⟨U, hU⟩ := hx
  set e := EuclideanSpace.equiv (Fin N) ℝ
  have h1 : AnalyticAt ℝ (fun x => R.chartJacobian Y (e x)) x :=
    (analyticAt_chartJacobian Y _).comp ((e : EuclideanSpace ℝ (Fin N) →L[ℝ] (Fin N → ℝ)).analyticAt x)
  have h2 : AnalyticAt ℝ (fun x => Ring.inverse (R.chartJacobian Y (e x))) x := by
    have := analyticAt_inverse (𝕜 := ℝ) U
    rw [hU] at this
    exact AnalyticAt.comp (g := Ring.inverse) (f := fun x => R.chartJacobian Y (e x)) this h1
  have h3 := ((ContinuousLinearMap.apply ℝ (Fin N → ℝ) (Pi.single i (1 : ℝ))).analyticAt _).comp h2
  exact ((e.symm : (Fin N → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin N)).analyticAt _).comp h3

theorem sum_smul_single (z : Fin N → ℝ) : ∑ i, z i • (Pi.single i (1 : ℝ) : Fin N → ℝ) = z := by
  ext a
  simp [Pi.single_apply]

/-- Where `J` is invertible, the fields `Vᵢ` span the tangent space. -/
theorem chartField_span (Y : Module.Basis (Fin N) ℝ R.lieAlgebra) {x : EuclideanSpace ℝ (Fin N)}
    (hx : IsUnit (R.chartJacobian Y (EuclideanSpace.equiv (Fin N) ℝ x)))
    (ξ : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ) (hξ : ξ ≠ 0) : ∃ i, ξ (R.chartField Y i x) ≠ 0 := by
  by_contra h
  simp only [not_exists, not_not] at h
  apply hξ
  set e := EuclideanSpace.equiv (Fin N) ℝ with he
  set A := R.chartJacobian Y (e x) with hA
  refine ContinuousLinearMap.ext fun y => ?_
  have hy : y = ∑ i, (A (e y)) i • R.chartField Y i x := by
    apply e.injective
    simp only [map_sum, map_smul, chartField, ← he, ← hA, ContinuousLinearEquiv.apply_symm_apply]
    have h1 : ∑ i, (A (e y)) i • (Ring.inverse A) (Pi.single i 1) =
        (Ring.inverse A) (∑ i, (A (e y)) i • Pi.single i 1) := by
      rw [map_sum]
      simp only [map_smul]
    rw [h1, sum_smul_single]
    show e y = (Ring.inverse A * A) (e y)
    rw [Ring.inverse_mul_cancel A hx, one_apply_eq_self]
  rw [hy, map_sum]
  simp [h]

/-- `J(x) (Vᵢ x) = eᵢ` where `J(x)` is invertible. -/
theorem chartJacobian_chartField (Y : Module.Basis (Fin N) ℝ R.lieAlgebra)
    {x : EuclideanSpace ℝ (Fin N)}
    (hx : IsUnit (R.chartJacobian Y (EuclideanSpace.equiv (Fin N) ℝ x))) (i : Fin N) :
    R.chartJacobian Y (EuclideanSpace.equiv (Fin N) ℝ x)
      (EuclideanSpace.equiv (Fin N) ℝ (R.chartField Y i x)) = Pi.single i 1 := by
  simp only [chartField, ContinuousLinearEquiv.apply_symm_apply]
  show (R.chartJacobian Y _ * Ring.inverse (R.chartJacobian Y _)) (Pi.single i 1) = _
  rw [Ring.mul_inverse_cancel _ hx, one_apply_eq_self]

/-- **The words are derivatives along the fields `Vᵢ`.** For a Harish-Chandra module structure
`(ρ, dπ)` on the Harish-Chandra space of `π` (its smooth `K`-finite vectors) and a basis `Y` of
`𝔤`, at every point `x` where the matrix `J(x)` is invertible, the word function of `i :: w`
equals the derivative of the word function of `w` along `Vᵢ(x)`. -/
theorem chartWordFun_cons_eq_fderiv (hHC : IsHarishChandraModuleOf R π ρ dπ)
    (Y : Module.Basis (Fin N) ℝ R.lieAlgebra) (F : π.Space →L[ℂ] ℂ)
    (u : harishChandraSpace R π) (i : Fin N) (w : List (Fin N)) {x : EuclideanSpace ℝ (Fin N)}
    (hx : IsUnit (R.chartJacobian Y (EuclideanSpace.equiv (Fin N) ℝ x))) :
    (chartWordFun R π dπ Y F u (i :: w) ∘ EuclideanSpace.equiv (Fin N) ℝ) x =
      fderiv ℝ (chartWordFun R π dπ Y F u w ∘ EuclideanSpace.equiv (Fin N) ℝ) x
        (R.chartField Y i x) := by
  set e := EuclideanSpace.equiv (Fin N) ℝ with he
  have hfd := (hasFDerivAt_chartWordFun hHC Y F u w (e x)).comp x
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

/-- If `∑_{j ≤ m} cⱼ Δʲ u = 0` for `Δ = ∑ₐ dπ(1 ⊗ Yₐ)²`, then `∑_{j ≤ m} cⱼ ∑_{i : Fin j → Fin N}
(word function of squareWord i)(s) = 0` at every `s`. -/
theorem sum_chartWordFun_squareWord (Y : Module.Basis (Fin N) ℝ R.lieAlgebra)
    (F : π.Space →L[ℂ] ℂ) (u : harishChandraSpace R π) (m : ℕ) (c : ℕ → ℂ)
    (hrel : ∑ j ∈ Finset.range (m + 1), c j • (R.laplacian dπ Y ^ j) u = 0)
    (s : Fin N → ℝ) :
    ∑ j ∈ Finset.range (m + 1),
      c j * ∑ i : Fin j → Fin N,
        chartWordFun R π dπ Y F u (Langlands.Analysis.squareWord i) s = 0 := by
  let L : harishChandraSpace R π →ₗ[ℂ] ℂ :=
    (F : π.Space →ₗ[ℂ] ℂ) ∘ₗ (π.action (R.productChart Y s) : π.Space →ₗ[ℂ] π.Space) ∘ₗ
      (harishChandraSpace R π).subtype
  have key : ∀ j : ℕ, ∑ i : Fin j → Fin N,
      chartWordFun R π dπ Y F u (Langlands.Analysis.squareWord i) s =
        L ((R.laplacian dπ Y ^ j) u) := by
    intro j
    rw [show R.laplacian dπ Y = ∑ a, dπ ((1 : ℂ) ⊗ₜ[ℝ] Y a) * dπ ((1 : ℂ) ⊗ₜ[ℝ] Y a) from rfl,
      Langlands.Analysis.sum_mul_self_pow_eq_sum_squareWord, LinearMap.sum_apply, map_sum]
    rfl
  simp only [key]
  calc ∑ j ∈ Finset.range (m + 1), c j * L ((R.laplacian dπ Y ^ j) u)
      = L (∑ j ∈ Finset.range (m + 1), c j • (R.laplacian dπ Y ^ j) u) := by
        rw [map_sum]
        simp only [map_smul, smul_eq_mul]
    _ = 0 := by rw [hrel, map_zero]

/-- **Elliptic regularity on the chart.** Let `π` be admissible, `(ρ, dπ)` a Harish-Chandra module
structure on its Harish-Chandra space (the smooth `K`-finite vectors), and `Y` a basis of `𝔤`
orthonormal for `lieTraceForm`. Then for every continuous complex-linear functional `F` and every
vector `u` of the Harish-Chandra space, `s ↦ F (π(P(s)) u)` is real analytic at `0`. -/
theorem analyticAt_chartWordFun_nil (hadm : IsAdmissibleLC π.action R.maximalCompact)
    (hHC : IsHarishChandraModuleOf R π ρ dπ) {Y : Module.Basis (Fin N) ℝ R.lieAlgebra}
    (hY : ∀ a b, R.lieTraceForm (Y a) (Y b) = if a = b then 1 else 0) (F : π.Space →L[ℂ] ℂ)
    (u : harishChandraSpace R π) :
    AnalyticAt ℝ (chartWordFun R π dπ Y F u [] ∘ EuclideanSpace.equiv (Fin N) ℝ) 0 := by
  obtain ⟨m, c, hc, hrel⟩ := exists_poly_laplacian R π hadm hHC hY u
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
    (fun w => chartWordFun R π dπ Y F u w ∘ e)
    ((contDiff_chartWordFun hHC Y F u []).comp e.contDiff).contDiffOn
    (fun i w x hx => chartWordFun_cons_eq_fderiv hHC Y F u i w hx) m c hc
    (fun x _ => sum_chartWordFun_squareWord Y F u m c hrel (e x))
  exact hA 0 h0

end Euclidean

/-- **Matrix coefficients of Harish-Chandra module vectors are analytic** (Knapp 1986, Theorem 8.7).
Let `π` be admissible and `(ρ, dπ)` a Harish-Chandra module structure on its Harish-Chandra space
(the smooth `K`-finite vectors). For every continuous complex-linear functional `F`, vector `u` of
the Harish-Chandra space and `X ∈ 𝔤`, `t ↦ F (π(exp (t • X)) u)` is real analytic at `0`. -/
theorem analyticAt_matrixCoeff_exp (hadm : IsAdmissibleLC π.action R.maximalCompact)
    (hHC : IsHarishChandraModuleOf R π ρ dπ) (F : π.Space →L[ℂ] ℂ)
    (u : harishChandraSpace R π) (X : R.lieAlgebra) :
    AnalyticAt ℝ (fun t : ℝ => F (π.action (R.exp (t • X)) (u : π.Space))) 0 := by
  by_cases hX : X = 0
  · subst hX
    simp only [smul_zero]
    exact analyticAt_const
  obtain ⟨N, Y, i₀, c, hY, rfl⟩ := R.exists_basis_orthonormal_smul X hX
  have hA := analyticAt_chartWordFun_nil hadm hHC hY F u
  set e := EuclideanSpace.equiv (Fin N) ℝ
  let v₀ : EuclideanSpace ℝ (Fin N) := e.symm (Pi.single i₀ c)
  have hfun : (fun t : ℝ => F (π.action (R.exp (t • c • Y i₀)) (u : π.Space))) =
      (chartWordFun R π dπ Y F u [] ∘ e) ∘ fun t : ℝ => t • v₀ := by
    funext t
    have h1 : t • (Pi.single i₀ c : Fin N → ℝ) = Function.update (0 : Fin N → ℝ) i₀ (t * c) := by
      ext a
      simp [Pi.single_apply, Function.update_apply]
    simp only [Function.comp_apply, v₀, map_smul, ContinuousLinearEquiv.apply_symm_apply,
      chartWordFun, List.map_nil, List.prod_nil, Module.End.one_apply, h1,
      productChart_update_zero, smul_smul]
  rw [hfun]
  refine AnalyticAt.comp_of_eq hA (analyticAt_id.smul analyticAt_const) ?_
  simp

end RealReductiveGroup

end Langlands.RealReductive
