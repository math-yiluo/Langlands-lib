import Langlands.Representation.RealReductive.LieDerivativeFrechetLinearity
import Langlands.Representation.RealReductive.OrbitDirectionalSmooth
import Langlands.Representation.RealReductive.SmoothVectors
import Langlands.Geometry.Manifold.SmoothGroupLieDifferential
import Langlands.Geometry.Manifold.VectorFieldCommutator
import Mathlib.Analysis.LocallyConvex.SeparatingDual

/-!
# The derived action on the smooth vectors of a Fréchet representation

Let `R : RealReductiveGroup 𝔸 G` and let `π` be a Fréchet representation of `G`, with smooth
vectors `V^∞ = smoothVectorsFrechet R π` and derivatives `dπ(X) = lieDerivativeFrechet R π X`
(the limits of the difference quotients along `t ↦ exp (t X)`). This module proves:

* `lieDerivativeFrechet_mem`: `dπ(X)` maps `V^∞` into `V^∞`, and it is complex linear there
  (`lieDerivativeFrechet_add`, `lieDerivativeFrechet_smul`);
* `action_mem_smoothVectorsFrechet`: `V^∞` is `G`-stable, and `action_lieDerivativeFrechet`:
  `π(g) dπ(X) v = dπ(Ad(g) X) π(g) v` (Knapp 1986, Proposition 3.11);
* `contMDiff_orbitCoefficientFrechet`: for `v ∈ V^∞` and a continuous linear form `f`, the
  matrix coefficients `g ↦ f(π(g) dπ(X₁) ⋯ dπ(Xₖ) v)` are smooth for the exponential charts of
  `G`;
* `lieDerivativeFrechet_add_left`, `lieDerivativeFrechet_smul_left`: `X ↦ dπ(X) v` is real
  linear on `V^∞`; `lieDerivativeFrechet_lie`: `dπ([X, Y]) = dπ(X) dπ(Y) - dπ(Y) dπ(X)` on
  `V^∞` (Knapp 1986, Proposition 3.9);
* `hasDerivAt_action_of_hasDerivAt_toUnits`: along a curve `γ` through `1` with derivative `Y`
  in `𝔸`, `t ↦ f(π(γ t) v)` has derivative `f(dπ(Y) v)` at `0`.

Smoothness of the coefficients is `RealReductiveGroup.contMDiff_of_hasDerivAt_exp` applied to the
family indexed by words. Identities in the carrier are tested against continuous linear forms,
which separate points (`FrechetRepresentation.instSeparatingDual`, Hahn–Banach).
-/

noncomputable section

open Filter Topology Set
open scoped Manifold ContDiff

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

/-- Continuous complex linear forms separate the points of a Fréchet carrier: a complex
form of the geometric Hahn–Banach theorem (`RCLike.geometric_hahn_banach_point_point`). -/
instance FrechetRepresentation.instSeparatingDual {G : Type v} [Group G] [TopologicalSpace G]
    (π : FrechetRepresentation.{v, w} G) : SeparatingDual ℂ π.Space := by
  refine ⟨fun x hx => ?_⟩
  obtain ⟨f, hf⟩ := RCLike.geometric_hahn_banach_point_point (𝕜 := ℂ) hx
  refine ⟨f, fun h => ?_⟩
  simp [h] at hf

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G) (π : FrechetRepresentation.{v, w} G)

/-! ### Iterated derivatives and the space of smooth vectors -/

/-- `dπ(Xs) dπ(X) v = dπ(Xs ++ [X]) v`. -/
theorem iteratedLieDerivativeFrechet_lieDerivativeFrechet (X : R.lieAlgebra)
    (Xs : List R.lieAlgebra) (v : π.Space) :
    iteratedLieDerivativeFrechet R π Xs (lieDerivativeFrechet R π X v) =
      iteratedLieDerivativeFrechet R π (Xs ++ [X]) v := by
  induction Xs with
  | nil => rfl
  | cons Y Ys ih => simp only [iteratedLieDerivativeFrechet_cons, ih, List.cons_append]

/-- `exp (Ad(g) X) = g exp X g⁻¹`. -/
theorem RealReductiveGroup.exp_adjoint_apply (g : G) (X : R.lieAlgebra) :
    R.exp (R.adjoint g X) = g * R.exp X * g⁻¹ := by
  let := moduleNormedRing 𝔸
  let := moduleNormedAlgebra 𝔸
  have := moduleNormedRing_completeSpace 𝔸
  let : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  apply R.toUnits_injective
  apply Units.ext
  simp only [RealReductiveGroup.coe_toUnits_exp, RealReductiveGroup.coe_adjoint_apply, map_mul,
    map_inv, Units.val_mul]
  exact NormedSpace.exp_units_conj (R.toUnits g) (X : 𝔸)

omit [IsTopologicalGroup G] in
/-- `π(g⁻¹) π(g) = 1`. -/
theorem FrechetRepresentation.action_inv_apply_action (g : G) (z : π.Space) :
    π.action g⁻¹ (π.action g z) = z := by
  change (π.action g⁻¹ * π.action g) z = z
  rw [← map_mul, inv_mul_cancel, map_one]
  rfl

variable {R π}

/-- At a smooth vector the derivative along every `X` exists. -/
theorem hasLieDerivativeFrechet_of_mem {v : π.Space} (hv : v ∈ smoothVectorsFrechet R π)
    (X : R.lieAlgebra) : HasLieDerivativeFrechet R π X v (lieDerivativeFrechet R π X v) :=
  ((mem_smoothVectorsFrechet_iff R π v).mp hv [] ).1 X

/-- The orbit map of a smooth vector is continuous. -/
theorem continuous_action_of_mem {v : π.Space} (hv : v ∈ smoothVectorsFrechet R π) :
    Continuous fun g : G => π.action g v :=
  ((mem_smoothVectorsFrechet_iff R π v).mp hv []).2

/-- **`V^∞` is stable under the derivatives**: `dπ(X) v` is smooth for smooth `v`. -/
theorem lieDerivativeFrechet_mem {v : π.Space} (hv : v ∈ smoothVectorsFrechet R π)
    (X : R.lieAlgebra) : lieDerivativeFrechet R π X v ∈ smoothVectorsFrechet R π := by
  rw [mem_smoothVectorsFrechet_iff] at hv ⊢
  intro Xs
  have h := hv (Xs ++ [X])
  rw [iteratedLieDerivativeFrechet_lieDerivativeFrechet]
  refine ⟨fun Y => ?_, h.2⟩
  rw [iteratedLieDerivativeFrechet_cons, iteratedLieDerivativeFrechet_lieDerivativeFrechet]
  exact h.1 Y

/-! ### Linearity in the vector -/

/-- `dπ(X)` is additive on `V^∞`. -/
theorem lieDerivativeFrechet_add {v w : π.Space} (hv : v ∈ smoothVectorsFrechet R π)
    (hw : w ∈ smoothVectorsFrechet R π) (X : R.lieAlgebra) :
    lieDerivativeFrechet R π X (v + w) =
      lieDerivativeFrechet R π X v + lieDerivativeFrechet R π X w :=
  ((hasLieDerivativeFrechet_of_mem hv X).add
    (hasLieDerivativeFrechet_of_mem hw X)).lieDerivativeFrechet_eq

/-- `dπ(X)` is complex homogeneous on `V^∞`. -/
theorem lieDerivativeFrechet_smul {v : π.Space} (hv : v ∈ smoothVectorsFrechet R π) (c : ℂ)
    (X : R.lieAlgebra) :
    lieDerivativeFrechet R π X (c • v) = c • lieDerivativeFrechet R π X v :=
  ((hasLieDerivativeFrechet_of_mem hv X).const_smul c).lieDerivativeFrechet_eq

/-! ### Equivariance -/

/-- **Equivariance of the derivative** (Knapp 1986, Proposition 3.11): if `w = dπ(X) v`, then
`π(g) w = dπ(Ad(g) X) π(g) v`. -/
theorem HasLieDerivativeFrechet.action (g : G) {X : R.lieAlgebra} {v w : π.Space}
    (h : HasLieDerivativeFrechet R π X v w) :
    HasLieDerivativeFrechet R π (R.adjoint g X) (π.action g v) (π.action g w) := by
  unfold HasLieDerivativeFrechet at h ⊢
  refine (((π.action g).continuous.tendsto w).comp h).congr fun t => ?_
  have he : R.exp (t • R.adjoint g X) = g * R.exp (t • X) * g⁻¹ := by
    rw [← map_smul]; exact R.exp_adjoint_apply g (t • X)
  have hm : π.action (g * R.exp (t • X) * g⁻¹) (π.action g v) =
      π.action g (π.action (R.exp (t • X)) v) := by
    rw [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, π.action_inv_apply_action]
  simp only [Function.comp_apply]
  rw [he, hm, ContinuousLinearMap.map_smul_of_tower, map_sub]

/-- `π(g) dπ(X) v = dπ(Ad(g) X) π(g) v` for smooth `v`. -/
theorem action_lieDerivativeFrechet (g : G) {v : π.Space} (hv : v ∈ smoothVectorsFrechet R π)
    (X : R.lieAlgebra) :
    π.action g (lieDerivativeFrechet R π X v) =
      lieDerivativeFrechet R π (R.adjoint g X) (π.action g v) :=
  (((hasLieDerivativeFrechet_of_mem hv X).action g).lieDerivativeFrechet_eq).symm

/-- `dπ(Xs) π(g) v = π(g) dπ(Ad(g⁻¹) Xs) v` for smooth `v`. -/
theorem iteratedLieDerivativeFrechet_action (g : G) {v : π.Space}
    (hv : v ∈ smoothVectorsFrechet R π) (Xs : List R.lieAlgebra) :
    iteratedLieDerivativeFrechet R π Xs (π.action g v) =
      π.action g (iteratedLieDerivativeFrechet R π (Xs.map (R.adjoint g⁻¹)) v) := by
  induction Xs with
  | nil => rfl
  | cons X Xs ih =>
    have h := ((((mem_smoothVectorsFrechet_iff R π v).mp hv (Xs.map (R.adjoint g⁻¹))).1
      (R.adjoint g⁻¹ X)).action g)
    rw [← LinearEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one, LinearEquiv.coe_one,
      id_eq] at h
    rw [iteratedLieDerivativeFrechet_cons, ih, h.lieDerivativeFrechet_eq, List.map_cons]

/-- **`V^∞` is `G`-stable.** -/
theorem action_mem_smoothVectorsFrechet (g : G) {v : π.Space}
    (hv : v ∈ smoothVectorsFrechet R π) : π.action g v ∈ smoothVectorsFrechet R π := by
  rw [mem_smoothVectorsFrechet_iff]
  intro Xs
  refine ⟨fun X => ?_, ?_⟩
  · rw [iteratedLieDerivativeFrechet_cons, iteratedLieDerivativeFrechet_action g hv]
    have h := ((((mem_smoothVectorsFrechet_iff R π v).mp hv (Xs.map (R.adjoint g⁻¹))).1
      (R.adjoint g⁻¹ X)).action g)
    rw [← LinearEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one, LinearEquiv.coe_one,
      id_eq] at h
    rw [h.lieDerivativeFrechet_eq]
    exact h
  · rw [iteratedLieDerivativeFrechet_action g hv]
    have hc := ((mem_smoothVectorsFrechet_iff R π v).mp hv (Xs.map (R.adjoint g⁻¹))).2
    have hm : Continuous fun g' : G => g' * g := continuous_id.mul continuous_const
    refine (hc.comp hm).congr fun g' => ?_
    simp only [Function.comp_apply, map_mul, mul_apply_eq_comp]

/-! ### Matrix coefficients of smooth vectors -/

variable (R π) in
/-- The matrix coefficients `g ↦ f(π(g) dπ(X₁) ⋯ dπ(Xₖ) v)` of a vector `v` and a continuous
linear form `f`, indexed by the word `Xs = [X₁, …, Xₖ]`. -/
def orbitCoefficientFrechet (f : StrongDual ℂ π.Space) (v : π.Space) (Xs : List R.lieAlgebra)
    (g : G) : ℂ :=
  f (π.action g (iteratedLieDerivativeFrechet R π Xs v))

/-- A derivative `w = dπ(X) u` is the derivative of every coefficient `s ↦ f(π(y exp(sX)) u)`
at `0`. -/
theorem HasLieDerivativeFrechet.hasDerivAt (f : StrongDual ℂ π.Space) (y : G)
    {X : R.lieAlgebra} {u w : π.Space} (h : HasLieDerivativeFrechet R π X u w) :
    HasDerivAt (fun s : ℝ => f (π.action (y * R.exp (s • X)) u)) (f (π.action y w)) 0 := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hc : Continuous fun z => f (π.action y z) := f.continuous.comp (π.action y).continuous
  refine ((hc.tendsto w).comp h).congr fun t => ?_
  simp only [Function.comp_apply, slope_def_module, sub_zero, zero_smul,
    RealReductiveGroup.exp_zero, map_mul, mul_apply_eq_comp, map_one, one_apply_eq_self]
  rw [ContinuousLinearMap.map_smul_of_tower, ContinuousLinearMap.map_smul_of_tower, map_sub,
    map_sub]

/-- The coefficients of a smooth vector are continuous. -/
theorem continuous_orbitCoefficientFrechet {v : π.Space} (hv : v ∈ smoothVectorsFrechet R π)
    (f : StrongDual ℂ π.Space) (Xs : List R.lieAlgebra) :
    Continuous (orbitCoefficientFrechet R π f v Xs) :=
  f.continuous.comp ((mem_smoothVectorsFrechet_iff R π v).mp hv Xs).2

/-- The coefficients of a smooth vector are differentiated along one-parameter subgroups by
lengthening the word. -/
theorem hasDerivAt_orbitCoefficientFrechet {v : π.Space} (hv : v ∈ smoothVectorsFrechet R π)
    (f : StrongDual ℂ π.Space) (Xs : List R.lieAlgebra) (X : R.lieAlgebra) (y : G) :
    HasDerivAt (fun s : ℝ => orbitCoefficientFrechet R π f v Xs (y * R.exp (s • X)))
      (orbitCoefficientFrechet R π f v (X :: Xs) y) 0 :=
  (((mem_smoothVectorsFrechet_iff R π v).mp hv Xs).1 X).hasDerivAt f y

/-! ### Smoothness of the matrix coefficients, linearity and the bracket -/

section Smooth

local instance : NormedRing 𝔸 := moduleNormedRing 𝔸
local instance : NormedAlgebra ℝ 𝔸 := moduleNormedAlgebra 𝔸
local instance : CompleteSpace 𝔸 := moduleNormedRing_completeSpace 𝔸
local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) ∞ G := R.lieGroup ∞
local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) (minSmoothness ℝ 3) G := R.lieGroup _

/-- **The matrix coefficients of a smooth vector are smooth**: for `v ∈ V^∞`, a continuous
linear form `f` and a word `Xs`, `g ↦ f(π(g) dπ(Xs) v)` is smooth for the exponential charts of
`G` (`RealReductiveGroup.contMDiff_of_hasDerivAt_exp`). -/
theorem contMDiff_orbitCoefficientFrechet {v : π.Space} (hv : v ∈ smoothVectorsFrechet R π)
    (f : StrongDual ℂ π.Space) (Xs : List R.lieAlgebra) :
    ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, ℂ) ∞ (orbitCoefficientFrechet R π f v Xs) :=
  R.contMDiff_of_hasDerivAt_exp (orbitCoefficientFrechet R π f v) (fun X Xs => X :: Xs)
    (continuous_orbitCoefficientFrechet hv f) (hasDerivAt_orbitCoefficientFrechet hv f) Xs

/-- In the exponential chart at `g`, the coefficient `Z ↦ f(π(g exp Z) v)` of a smooth vector
is differentiable at `0`, with derivative `X ↦ f(π(g) dπ(X) v)`. -/
theorem exists_hasFDerivAt_orbitCoefficientFrechet {v : π.Space} (hv : v ∈ smoothVectorsFrechet R π)
    (f : StrongDual ℂ π.Space) (g : G) :
    ∃ L : R.lieAlgebra →L[ℝ] ℂ,
      HasFDerivAt (fun Z : R.lieAlgebra => f (π.action (g * R.exp Z) v)) L 0 ∧
        ∀ X, L X = f (π.action g (lieDerivativeFrechet R π X v)) :=
  ⟨_, R.hasFDerivAt_expDerivative (orbitCoefficientFrechet R π f v) (fun X Xs => X :: Xs)
      (continuous_orbitCoefficientFrechet hv f) (hasDerivAt_orbitCoefficientFrechet hv f)
      [] g,
    fun X => R.expDerivative_apply (orbitCoefficientFrechet R π f v) (fun X Xs => X :: Xs)
      (continuous_orbitCoefficientFrechet hv f) (hasDerivAt_orbitCoefficientFrechet hv f)
      [] g X⟩

/-- **The derivative is additive in the direction** on smooth vectors. -/
theorem lieDerivativeFrechet_add_left {v : π.Space} (hv : v ∈ smoothVectorsFrechet R π)
    (X Y : R.lieAlgebra) :
    lieDerivativeFrechet R π (X + Y) v =
      lieDerivativeFrechet R π X v + lieDerivativeFrechet R π Y v := by
  refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr fun f => ?_
  have h := R.step_add (orbitCoefficientFrechet R π f v) (fun X Xs => X :: Xs)
    (continuous_orbitCoefficientFrechet hv f) (hasDerivAt_orbitCoefficientFrechet hv f)
    [] 1 X Y
  simpa [orbitCoefficientFrechet] using h

/-- **The derivative is real homogeneous in the direction** on smooth vectors. -/
theorem lieDerivativeFrechet_smul_left {v : π.Space} (hv : v ∈ smoothVectorsFrechet R π)
    (c : ℝ) (X : R.lieAlgebra) :
    lieDerivativeFrechet R π (c • X) v = (c : ℂ) • lieDerivativeFrechet R π X v := by
  refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr fun f => ?_
  have h := R.step_smul (orbitCoefficientFrechet R π f v) (fun X Xs => X :: Xs)
    (continuous_orbitCoefficientFrechet hv f) (hasDerivAt_orbitCoefficientFrechet hv f)
    [] 1 c X
  simpa [orbitCoefficientFrechet] using h

/-- **The bracket relation** (Knapp 1986, Proposition 3.9): on smooth vectors,
`dπ([X, Y]) = dπ(X) dπ(Y) - dπ(Y) dπ(X)`. The proof applies the commutator of invariant
derivatives of the smooth coefficients (`groupDirectionalValue_commutator_of_vectorFieldCommutator`)
and identifies the bracket of the exponential charts with the commutator of `𝔸`
(`RealReductiveGroup.expChartLieEquiv`). -/
theorem lieDerivativeFrechet_lie {v : π.Space} (hv : v ∈ smoothVectorsFrechet R π)
    (X Y : R.lieAlgebra) :
    lieDerivativeFrechet R π ⁅X, Y⁆ v =
      lieDerivativeFrechet R π X (lieDerivativeFrechet R π Y v) -
        lieDerivativeFrechet R π Y (lieDerivativeFrechet R π X v) := by
  refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr fun f => ?_
  have hc := continuous_orbitCoefficientFrechet hv f
  have hd := fun Xs X y => hasDerivAt_orbitCoefficientFrechet (R := R) hv f Xs X y
  have hgdv : ∀ (Z : R.lieAlgebra) (Xs : List R.lieAlgebra),
      Langlands.Geometry.Manifold.groupDirectionalValue 𝓘(ℝ, R.lieAlgebra)
        (R.expChartLieEquiv Z) (orbitCoefficientFrechet R π f v Xs) =
        orbitCoefficientFrechet R π f v (Z :: Xs) := fun Z Xs => funext fun g =>
    R.groupDirectionalValue_eq_of_hasDerivAt_exp (orbitCoefficientFrechet R π f v)
      (fun X Xs => X :: Xs) hc hd Z Xs g
  have hcomm :=
    Langlands.Geometry.Manifold.groupDirectionalValue_commutator_of_vectorFieldCommutator
    𝓘(ℝ, R.lieAlgebra) Langlands.Geometry.Manifold.smoothVectorFieldCommutator_proof
    (R.expChartLieEquiv X) (R.expChartLieEquiv Y) (contMDiff_orbitCoefficientFrechet hv f []) 1
  have hb : ⁅R.expChartLieEquiv X, R.expChartLieEquiv Y⁆ = R.expChartLieEquiv ⁅X, Y⁆ :=
    (R.expChartLieEquiv.map_lie X Y).symm
  rw [hb, hgdv, hgdv, hgdv, hgdv, hgdv] at hcomm
  simpa [orbitCoefficientFrechet, map_sub] using hcomm

end Smooth

/-- For a smooth vector `v`, the real linear map `X ↦ dπ(X) v` (`lieDerivativeFrechet_add_left`,
`lieDerivativeFrechet_smul_left`). -/
def lieDerivativeLinear {v : π.Space} (hv : v ∈ smoothVectorsFrechet R π) :
    R.lieAlgebra →ₗ[ℝ] π.Space where
  toFun X := lieDerivativeFrechet R π X v
  map_add' := lieDerivativeFrechet_add_left hv
  map_smul' c X := lieDerivativeFrechet_smul_left hv c X

/-- `lieDerivativeLinear hv X = dπ(X) v`. -/
@[simp] theorem lieDerivativeLinear_apply {v : π.Space} (hv : v ∈ smoothVectorsFrechet R π)
    (X : R.lieAlgebra) : lieDerivativeLinear hv X = lieDerivativeFrechet R π X v :=
  rfl

/-- **Derivative along a curve through `1`**: if `γ(0) = 1` and `t ↦ γ(t)` has derivative `Y`
at `0` in `𝔸`, then for every smooth vector `v` and continuous linear form `f`,
`t ↦ f(π(γ t) v)` has derivative `f(dπ(Y) v)` at `0`. -/
theorem hasDerivAt_action_of_hasDerivAt_toUnits {v : π.Space}
    (hv : v ∈ smoothVectorsFrechet R π) (f : StrongDual ℂ π.Space) {γ : ℝ → G}
    {Y : R.lieAlgebra} (h₀ : γ 0 = 1)
    (hγ : HasDerivAt (fun t : ℝ => ((R.toUnits (γ t) : 𝔸ˣ) : 𝔸)) (Y : 𝔸) 0) :
    HasDerivAt (fun t : ℝ => f (π.action (γ t) v)) (f (lieDerivativeFrechet R π Y v)) 0 := by
  let := moduleNormedRing 𝔸
  let := moduleNormedAlgebra 𝔸
  have := moduleNormedRing_completeSpace 𝔸
  have hc : HasDerivAt (R.expChart 1 ∘ γ) Y 0 := R.hasDerivAt_expChart_one h₀ hγ
  have hγc : ContinuousAt γ 0 :=
    (Units.isOpenEmbedding_val.isEmbedding.comp R.isEmbedding).continuousAt_iff.2
      hγ.continuousAt
  obtain ⟨L, hL, hLX⟩ := exists_hasFDerivAt_orbitCoefficientFrechet hv f (1 : G)
  have hL' : HasFDerivAt (fun Z : R.lieAlgebra => f (π.action (1 * R.exp Z) v)) L
      ((R.expChart 1 ∘ γ) 0) := by
    simp only [Function.comp_apply, h₀]
    rw [R.expChart_self]
    exact hL
  have hcomp := hL'.comp_hasDerivAt (0 : ℝ) hc
  have hsrc : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ (R.expChart 1).source := by
    refine hγc.eventually ((R.expChart 1).open_source.mem_nhds ?_)
    rw [h₀]
    exact (R.expChartedSpace).mem_chart_source 1
  have hev : (fun t : ℝ => f (π.action (γ t) v)) =ᶠ[𝓝 0]
      (fun Z : R.lieAlgebra => f (π.action (1 * R.exp Z) v)) ∘ (R.expChart 1 ∘ γ) := by
    filter_upwards [hsrc] with t ht
    simp only [Function.comp_apply]
    rw [← R.expChart_symm_apply, (R.expChart 1).left_inv ht]
  rw [hLX, map_one, one_apply_eq_self] at hcomp
  exact hcomp.congr_of_eventuallyEq hev

end Langlands.RealReductive
