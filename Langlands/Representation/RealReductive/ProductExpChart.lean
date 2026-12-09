import Langlands.Representation.RealReductive.ExponentialOneParameterLaw
import Langlands.Representation.RealReductive.InnerType
import Langlands.Representation.RealReductive.SplitComponent
import Langlands.Representation.RealReductive.SmoothVectors
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Normed.Algebra.Exponential

/-! # Products of one-parameter subgroups as coordinates on a linear real reductive group -/

noncomputable section
set_option autoImplicit false

open Set Filter Topology

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

/-- The real scalars of a Fréchet representation, obtained by restriction of scalars, form a
scalar tower with the complex ones. -/
theorem FrechetRepresentation.isScalarTower_real {G : Type v} [Group G] [TopologicalSpace G]
    (π : FrechetRepresentation.{v, w} G) : IsScalarTower ℝ ℂ π.Space :=
  IsScalarTower.of_algebraMap_smul fun _ _ => rfl

attribute [local instance] FrechetRepresentation.isScalarTower_real

/-- A finite product, in list order, of analytic functions into a normed algebra is analytic. -/
theorem analyticAt_list_prod {E A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedRing A] [NormedAlgebra ℝ A] (L : List (E → A)) (x : E)
    (h : ∀ f ∈ L, AnalyticAt ℝ f x) :
    AnalyticAt ℝ (fun y => (L.map fun f => f y).prod) x := by
  induction L with
  | nil => simpa using analyticAt_const
  | cons f L ih =>
    simp only [List.map_cons, List.prod_cons]
    exact (h f (by simp)).fun_mul (ih fun g hg => h g (by simp [hg]))

namespace RealReductiveGroup

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)

/-- `exp (Ad(g) X) = g exp(X) g⁻¹`. -/
theorem exp_adjoint_eq (g : G) (X : R.lieAlgebra) :
    R.exp (R.adjoint g X) = g * R.exp X * g⁻¹ := by
  let := moduleNormedRing 𝔸
  let := moduleNormedAlgebra 𝔸
  have := moduleNormedRing_completeSpace 𝔸
  let : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  apply R.toUnits_injective
  apply Units.ext
  simp only [coe_toUnits_exp, coe_adjoint_apply, map_mul, map_inv, Units.val_mul]
  exact NormedSpace.exp_units_conj (R.toUnits g) (X : 𝔸)

variable {n : ℕ}

/-- The factors `exp (s₀ Y₀), …, exp (s_{n-1} Y_{n-1})` of the product of one-parameter
subgroups along `Y`. -/
def chartFactors (Y : Fin n → R.lieAlgebra) (s : Fin n → ℝ) : List G :=
  List.ofFn fun k => R.exp (s k • Y k)

/-- The product `exp (s₀ Y₀) ⋯ exp (s_{n-1} Y_{n-1})`. -/
def productChart (Y : Fin n → R.lieAlgebra) (s : Fin n → ℝ) : G :=
  (R.chartFactors Y s).prod

/-- The tail `exp (s_{j+1} Y_{j+1}) ⋯ exp (s_{n-1} Y_{n-1})` of the product after the `j`-th
factor. -/
def chartTail (Y : Fin n → R.lieAlgebra) (s : Fin n → ℝ) (j : Fin n) : G :=
  ((R.chartFactors Y s).drop (j + 1)).prod

theorem take_chartFactors_update (Y : Fin n → R.lieAlgebra) (s : Fin n → ℝ) (j : Fin n)
    (t : ℝ) :
    (R.chartFactors Y (Function.update s j t)).take j = (R.chartFactors Y s).take j := by
  apply List.ext_getElem (by simp [chartFactors])
  intro i h₁ h₂
  have hi : i < j := by simp [chartFactors] at h₁; omega
  simp only [chartFactors, List.getElem_take, List.getElem_ofFn]
  rw [Function.update_of_ne]
  intro h
  rw [Fin.ext_iff] at h
  simp only at h
  omega

theorem drop_chartFactors_update (Y : Fin n → R.lieAlgebra) (s : Fin n → ℝ) (j : Fin n)
    (t : ℝ) :
    (R.chartFactors Y (Function.update s j t)).drop (j + 1) =
      (R.chartFactors Y s).drop (j + 1) := by
  apply List.ext_getElem (by simp [chartFactors])
  intro i h₁ h₂
  simp only [chartFactors, List.getElem_drop, List.getElem_ofFn]
  rw [Function.update_of_ne]
  intro h
  rw [Fin.ext_iff] at h
  simp only at h
  omega

theorem chartTail_update (Y : Fin n → R.lieAlgebra) (s : Fin n → ℝ) (j : Fin n) (t : ℝ) :
    R.chartTail Y (Function.update s j t) j = R.chartTail Y s j := by
  rw [chartTail, chartTail, drop_chartFactors_update]

/-- Splitting the product at the `j`-th factor. -/
theorem productChart_eq_mul (Y : Fin n → R.lieAlgebra) (s : Fin n → ℝ) (j : Fin n) :
    R.productChart Y s =
      ((R.chartFactors Y s).take j).prod * R.exp (s j • Y j) * R.chartTail Y s j := by
  have hj : (j : ℕ) < (R.chartFactors Y s).length := by simp [chartFactors]
  rw [productChart, chartTail, ← List.prod_take_mul_prod_drop _ j, List.drop_eq_getElem_cons hj,
    List.prod_cons, mul_assoc]
  simp [chartFactors]

/-- Moving the `j`-th coordinate by `ε` multiplies the product on the right by
`exp (ε Ad(B⁻¹) Y_j)`, where `B` is the tail after the `j`-th factor. -/
theorem productChart_update_add (Y : Fin n → R.lieAlgebra) (s : Fin n → ℝ) (j : Fin n)
    (ε : ℝ) :
    R.productChart Y (Function.update s j (s j + ε)) =
      R.productChart Y s * R.exp (ε • R.adjoint (R.chartTail Y s j)⁻¹ (Y j)) := by
  rw [R.productChart_eq_mul Y _ j, R.productChart_eq_mul Y s j, take_chartFactors_update,
    chartTail_update, Function.update_self, exp_add_smul, ← map_smul, exp_adjoint_eq, inv_inv]
  simp only [mul_assoc, mul_inv_cancel_left]

theorem chartFactors_zero (Y : Fin n → R.lieAlgebra) :
    R.chartFactors Y 0 = List.replicate n 1 := by
  simp [chartFactors, List.ofFn_const]

theorem productChart_zero (Y : Fin n → R.lieAlgebra) : R.productChart Y 0 = 1 := by
  simp [productChart, chartFactors_zero]

theorem chartTail_zero (Y : Fin n → R.lieAlgebra) (j : Fin n) : R.chartTail Y 0 j = 1 := by
  simp [chartTail, chartFactors_zero]

/-- Along the `j`-th coordinate axis the product is the one-parameter subgroup of `Y j`. -/
theorem productChart_update_zero (Y : Fin n → R.lieAlgebra) (j : Fin n) (t : ℝ) :
    R.productChart Y (Function.update 0 j t) = R.exp (t • Y j) := by
  have h := R.productChart_update_add Y 0 j t
  simp only [Pi.zero_apply, zero_add, productChart_zero, chartTail_zero, inv_one, map_one,
    LinearEquiv.coe_one, id_eq, one_mul] at h
  exact h

theorem continuous_productChart (Y : Fin n → R.lieAlgebra) :
    Continuous (R.productChart Y) := by
  have h : R.productChart Y = fun s => ((List.finRange n).map fun k => R.exp (s k • Y k)).prod := by
    funext s
    rw [productChart, chartFactors, List.ofFn_eq_map]
  rw [h]
  exact continuous_list_prod _ fun k _ =>
    R.continuous_exp.comp ((continuous_apply k).smul continuous_const)

/-- The tail of the product, computed in `𝔸`. -/
theorem coe_toUnits_chartTail (Y : Fin n → R.lieAlgebra) (s : Fin n → ℝ) (j : Fin n) :
    letI := moduleNormedRing 𝔸
    ((R.toUnits (R.chartTail Y s j) : 𝔸ˣ) : 𝔸) =
      (((List.ofFn fun k (s : Fin n → ℝ) => NormedSpace.exp (s k • (Y k : 𝔸))).drop
        (j + 1)).map fun f => f s).prod := by
  let := moduleNormedRing 𝔸
  let φ : G →* 𝔸 := (Units.coeHom 𝔸).comp R.toUnits
  change φ (R.chartTail Y s j) = _
  rw [chartTail, map_list_prod, List.map_drop, List.map_drop, chartFactors, List.map_ofFn,
    List.map_ofFn]
  congr 2
  refine congrArg List.ofFn (funext fun k => ?_)
  simp [φ]

/-- The coordinates `J_{a j}(s)` of `Ad(B⁻¹) Y_j` in the basis `Y`, where `B` is the tail of the
product after the `j`-th factor. -/
def chartCoeff (Y : Module.Basis (Fin n) ℝ R.lieAlgebra) (s : Fin n → ℝ) (j a : Fin n) : ℝ :=
  Y.repr (R.adjoint (R.chartTail Y s j)⁻¹ (Y j)) a

theorem adjoint_chartTail_eq_sum (Y : Module.Basis (Fin n) ℝ R.lieAlgebra) (s : Fin n → ℝ)
    (j : Fin n) :
    R.adjoint (R.chartTail Y s j)⁻¹ (Y j) = ∑ a, R.chartCoeff Y s j a • Y a :=
  (Y.sum_repr _).symm

theorem chartCoeff_zero (Y : Module.Basis (Fin n) ℝ R.lieAlgebra) (j a : Fin n) :
    R.chartCoeff Y 0 j a = if a = j then 1 else 0 := by
  simp [chartCoeff, chartTail_zero, Finsupp.single_apply, eq_comm]

/-- The coefficients `J_{a j}` are real analytic. -/
theorem analyticAt_chartCoeff (Y : Module.Basis (Fin n) ℝ R.lieAlgebra) (j a : Fin n)
    (s : Fin n → ℝ) : AnalyticAt ℝ (fun s => R.chartCoeff Y s j a) s := by
  let := moduleNormedRing 𝔸
  let := moduleNormedAlgebra 𝔸
  have := moduleNormedRing_completeSpace 𝔸
  obtain ⟨ℓ, hℓ⟩ := LinearMap.exists_extend (K := ℝ) (p := R.lieAlgebra.toSubmodule)
    (Y.coord a)
  let ℓc : 𝔸 →L[ℝ] ℝ := LinearMap.toContinuousLinearMap ℓ
  let E : Fin n → (Fin n → ℝ) → 𝔸 := fun k s => NormedSpace.exp (s k • (Y k : 𝔸))
  let b : (Fin n → ℝ) → 𝔸 := fun s => (((List.ofFn E).drop (j + 1)).map fun f => f s).prod
  have hb' : ∀ s, b s = ((R.toUnits (R.chartTail Y s j) : 𝔸ˣ) : 𝔸) := fun s =>
    (R.coe_toUnits_chartTail Y s j).symm
  have hJ : (fun s => R.chartCoeff Y s j a) =
      fun s => ℓc (Ring.inverse (b s) * (Y j : 𝔸) * b s) := by
    funext s
    have h1 := LinearMap.congr_fun hℓ (R.adjoint (R.chartTail Y s j)⁻¹ (Y j))
    simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype,
      Module.Basis.coord_apply] at h1
    rw [chartCoeff, ← h1, hb', Ring.inverse_unit]
    simp only [ℓc, LinearMap.coe_toContinuousLinearMap']
    rw [coe_adjoint_apply, map_inv R.toUnits, inv_inv]
  rw [hJ]
  have hE : ∀ k, AnalyticAt ℝ (E k) s := fun k =>
    (NormedSpace.exp_analytic (𝕂 := ℝ) _).comp
      (((ContinuousLinearMap.proj k : (Fin n → ℝ) →L[ℝ] ℝ).analyticAt s).smul analyticAt_const)
  have hb : AnalyticAt ℝ b s := analyticAt_list_prod _ s fun f hf => by
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp (List.mem_of_mem_drop hf)
    exact hE k
  have hinv : AnalyticAt ℝ (fun s => Ring.inverse (b s)) s := by
    have h := analyticAt_inverse (𝕜 := ℝ) (R.toUnits (R.chartTail Y s j))
    rw [← hb'] at h
    exact h.comp hb
  exact (ℓc.analyticAt _).comp ((hinv.fun_mul analyticAt_const).fun_mul hb)

variable (π : FrechetRepresentation.{v, w} G)

/-- **Partial derivatives along the product.** Let `F` be a continuous complex-linear functional and
suppose `w` is the Lie derivative of `v` along `Ad(B⁻¹) Y_j` in the sense of
`HasLieDerivativeFrechet`, where `B` is the tail of the product after the `j`-th factor. Then the
`j`-th partial derivative of `s ↦ F (π(P(s)) v)` at `s` is `F (π(P(s)) w)`. -/
theorem hasDerivAt_productChart_update (Y : Fin n → R.lieAlgebra) (s : Fin n → ℝ) (j : Fin n)
    (F : π.Space →L[ℂ] ℂ) {v w : π.Space}
    (h : HasLieDerivativeFrechet R π (R.adjoint (R.chartTail Y s j)⁻¹ (Y j)) v w) :
    HasDerivAt (fun t => F (π.action (R.productChart Y (Function.update s j t)) v))
      (F (π.action (R.productChart Y s) w)) (s j) := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  let L : π.Space →L[ℂ] ℂ := F.comp (π.action (R.productChart Y s))
  refine ((L.continuous.tendsto w).comp h).congr fun t => ?_
  simp only [Function.comp_apply, R.productChart_update_add, Function.update_eq_self, map_mul,
    mul_apply_eq_comp, L, ContinuousLinearMap.coe_comp]
  rw [← map_sub, ← map_sub, ContinuousLinearMap.map_smul_of_tower,
    ContinuousLinearMap.map_smul_of_tower]

end RealReductiveGroup

end Langlands.RealReductive
