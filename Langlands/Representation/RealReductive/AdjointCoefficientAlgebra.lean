import Langlands.Representation.RealReductive.NilradicalDeterminant
import Langlands.Representation.RealReductive.Induction
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # Matrix coefficients of the adjoint action and smoothness along one-parameter subgroups -/

noncomputable section

open Filter NormedSpace Langlands.LinearLieGroup
open scoped Topology

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

/-! ### Smoothness from a derivative-closed family -/

section DerivClosed

variable {ι : Type*} {H : Type*} [Group H] [TopologicalSpace H] {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] {γ : ι → Multiplicative ℝ →* H}

/-- A family `S` of functions `H → E` is closed under right derivatives along the `γ i`: each
member is continuous, and for each `i` its right derivative along `γ i` exists at every point
and is again a member. -/
def IsRightDerivClosed (γ : ι → Multiplicative ℝ →* H) (S : Set (H → E)) : Prop :=
  ∀ f ∈ S, Continuous f ∧ ∀ i : ι, ∃ f' ∈ S, ∀ h : H,
    HasDerivAt (fun t : ℝ => f (h * γ i (Multiplicative.ofAdd t))) (f' h) 0

/-- A member of a family closed under right derivatives is smooth along the `γ i`. -/
theorem IsRightDerivClosed.isSmoothAlong {S : Set (H → E)} (hS : IsRightDerivClosed γ S)
    {f : H → E} (hf : f ∈ S) : IsSmoothAlong γ f := by
  choose hc d hd hdd using hS
  let D : List ι → S := fun w =>
    List.rec (motive := fun _ => S) ⟨f, hf⟩ (fun i _ Dw => ⟨d Dw Dw.2 i, hd _ _ i⟩) w
  let Df : List ι → H → E := fun w => (D w : H → E)
  have hD (w : List ι) : Df w ∈ S := (D w).2
  refine ⟨Df, rfl, fun w => hc _ (hD w), fun i w h => ?_⟩
  exact hdd _ (hD w) i h

/-- The iterated derivatives of a function smooth along the `γ i` form a family closed under
right derivatives. -/
theorem IsSmoothAlong.exists_isRightDerivClosed {f : H → E} (hf : IsSmoothAlong γ f) :
    ∃ S : Set (H → E), f ∈ S ∧ IsRightDerivClosed γ S := by
  obtain ⟨D, hD0, hDc, hDd⟩ := hf
  refine ⟨Set.range D, ⟨[], hD0⟩, ?_⟩
  rintro _ ⟨w, rfl⟩
  exact ⟨hDc w, fun i => ⟨D (i :: w), ⟨_, rfl⟩, fun h => hDd i w h⟩⟩

/-- If every member of `S` is continuous and has its right derivatives in the complex span of
`S`, then this span is closed under right derivatives. -/
theorem isRightDerivClosed_span [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] {S : Set (H → E)}
    (hS : ∀ f ∈ S, Continuous f ∧ ∀ i : ι, ∃ f' ∈ Submodule.span ℂ S, ∀ h : H,
      HasDerivAt (fun t : ℝ => f (h * γ i (Multiplicative.ofAdd t))) (f' h) 0) :
    IsRightDerivClosed γ (Submodule.span ℂ S : Set (H → E)) := by
  intro f hf
  induction hf using Submodule.span_induction with
  | mem f hf => exact hS f hf
  | zero =>
    exact ⟨continuous_const, fun i => ⟨0, zero_mem _, fun h => hasDerivAt_const _ _⟩⟩
  | add f g _ _ hf hg =>
    refine ⟨hf.1.add hg.1, fun i => ?_⟩
    obtain ⟨f', hf', hfd⟩ := hf.2 i
    obtain ⟨g', hg', hgd⟩ := hg.2 i
    exact ⟨f' + g', add_mem hf' hg', fun h => (hfd h).add (hgd h)⟩
  | smul c f _ hf =>
    refine ⟨hf.1.const_smul c, fun i => ?_⟩
    obtain ⟨f', hf', hfd⟩ := hf.2 i
    exact ⟨c • f', Submodule.smul_mem _ c hf', fun h => (hfd h).const_smul c⟩

/-- **Products of smooth functions are smooth**: if `f : H → ℂ` and `F : H → E` are smooth
along the `γ i`, so is `h ↦ f h • F h`. -/
theorem IsSmoothAlong.smul_of_isScalarTower [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] {f : H → ℂ} {F : H → E}
    (hf : IsSmoothAlong γ f) (hF : IsSmoothAlong γ F) :
    IsSmoothAlong γ (fun h => f h • F h) := by
  obtain ⟨S, hfS, hS⟩ := hf.exists_isRightDerivClosed
  obtain ⟨T, hFT, hT⟩ := hF.exists_isRightDerivClosed
  let U : Set (H → E) := {u | ∃ g ∈ S, ∃ G ∈ T, u = fun h => g h • G h}
  have hU : IsRightDerivClosed γ (Submodule.span ℂ U : Set (H → E)) := by
    refine isRightDerivClosed_span ?_
    rintro _ ⟨g, hg, G, hG, rfl⟩
    obtain ⟨hgc, hgd⟩ := hS g hg
    obtain ⟨hGc, hGd⟩ := hT G hG
    refine ⟨hgc.smul hGc, fun i => ?_⟩
    obtain ⟨g', hg', hg'd⟩ := hgd i
    obtain ⟨G', hG', hG'd⟩ := hGd i
    refine ⟨(fun h => g h • G' h) + fun h => g' h • G h,
      add_mem (Submodule.subset_span ⟨g, hg, G', hG', rfl⟩)
        (Submodule.subset_span ⟨g', hg', G, hG, rfl⟩), fun h => ?_⟩
    have := (hg'd h).smul (hG'd h)
    simp only [ofAdd_zero, map_one, mul_one] at this
    exact this
  exact hU.isSmoothAlong (Submodule.subset_span ⟨f, hfS, F, hFT, rfl⟩)

end DerivClosed

/-! ### Matrix coefficients of the adjoint action -/

section Coefficients

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

namespace RealReductiveGroup

variable (R : RealReductiveGroup 𝔸 G)

/-- The trace form is invariant under the adjoint action:
`B(Ad(g) a, b) = B(a, Ad(g⁻¹) b)`. -/
theorem traceForm_ad (g : G) (a b : 𝔸) :
    traceForm (R.ad g a) b = traceForm a (R.ad g⁻¹ b) := by
  rw [R.ad_apply, R.ad_apply, map_inv, inv_inv]
  have h1 : ((R.toUnits g : 𝔸ˣ) : 𝔸) * a * (((R.toUnits g)⁻¹ : 𝔸ˣ) : 𝔸) =
      ((R.toUnits g : 𝔸ˣ) : 𝔸) * (a * (((R.toUnits g)⁻¹ : 𝔸ˣ) : 𝔸)) := mul_assoc _ _ _
  rw [h1, traceForm_mul_left, traceForm_comm, mul_assoc a, traceForm_mul_left]

/-- **The matrix coefficient** `g ↦ B(Ad(g) a, b)` of the adjoint action, for the trace form
`B = traceForm`, as a complex-valued function on `G`. -/
def adCoeff (a b : 𝔸) (g : G) : ℂ :=
  (traceForm (R.ad g a) b : ℂ)

theorem adCoeff_apply (a b : 𝔸) (g : G) : R.adCoeff a b g = (traceForm (R.ad g a) b : ℂ) :=
  rfl

/-- Left translation of a matrix coefficient: `B(Ad(g⁻¹ x) a, b) = B(Ad(x) a, Ad(g) b)`. -/
theorem adCoeff_inv_mul (a b : 𝔸) (g x : G) :
    R.adCoeff a b (g⁻¹ * x) = R.adCoeff a (R.ad g b) x := by
  simp only [adCoeff_apply, R.ad_mul]
  rw [traceForm_ad, inv_inv]

theorem continuous_adCoeff (a b : 𝔸) : Continuous (R.adCoeff a b) := by
  have := IsModuleTopology.isTopologicalRing ℝ 𝔸
  let ψ : 𝔸 →ₗ[ℝ] ℝ :=
    (LinearMap.trace ℝ 𝔸) ∘ₗ (LinearMap.mul ℝ 𝔸) ∘ₗ (LinearMap.mulRight ℝ b)
  have hc : Continuous ψ := IsModuleTopology.continuous_of_linearMap ψ
  have hu : Continuous fun g : G => R.toUnits g := R.isEmbedding.continuous
  refine Complex.continuous_ofReal.comp (f := fun g => traceForm (R.ad g a) b) ?_
  change Continuous fun g => ψ (R.ad g a)
  simp only [R.ad_apply]
  exact hc.comp (((Units.continuous_val.comp hu).mul continuous_const).mul
    (Units.continuous_coe_inv.comp hu))

/-- The matrix coefficients as a real bilinear map into the functions on `G`. -/
def adCoeffBilin : 𝔸 →ₗ[ℝ] 𝔸 →ₗ[ℝ] (G → ℂ) :=
  LinearMap.mk₂ ℝ R.adCoeff
    (fun a a' b => funext fun g => by
      simp only [adCoeff_apply, map_add, traceForm_add_left, Complex.ofReal_add, Pi.add_apply])
    (fun c a b => funext fun g => by
      simp only [adCoeff_apply, map_smul, traceForm_smul_left, Complex.ofReal_mul,
        Pi.smul_apply, Complex.real_smul])
    (fun a b b' => funext fun g => by
      simp only [adCoeff_apply, traceForm_add_right, Complex.ofReal_add, Pi.add_apply])
    (fun c a b => funext fun g => by
      simp only [adCoeff_apply, traceForm_smul_right, Complex.ofReal_mul, Pi.smul_apply,
        Complex.real_smul])

/-- The complex span of all matrix coefficients `g ↦ B(Ad(g) a, b)`. -/
def adCoeffSpan : Submodule ℂ (G → ℂ) :=
  Submodule.span ℂ (Set.range fun p : 𝔸 × 𝔸 => R.adCoeff p.1 p.2)

theorem adCoeff_mem_adCoeffSpan (a b : 𝔸) : R.adCoeff a b ∈ R.adCoeffSpan :=
  Submodule.subset_span ⟨(a, b), rfl⟩

/-- **The matrix coefficients span a finite-dimensional space**: by bilinearity they are
combinations of the coefficients of the vectors of a basis of `𝔸`. -/
instance finiteDimensional_adCoeffSpan : FiniteDimensional ℂ R.adCoeffSpan := by
  classical
  let e := Module.finBasis ℝ 𝔸
  let S : Set (G → ℂ) := Set.range fun pq : Fin (Module.finrank ℝ 𝔸) ×
    Fin (Module.finrank ℝ 𝔸) => R.adCoeff (e pq.1) (e pq.2)
  have hS : S.Finite := Set.finite_range _
  have hle : R.adCoeffSpan ≤ Submodule.span ℂ S := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨a, b⟩, rfl⟩
    change R.adCoeffBilin a b ∈ Submodule.span ℂ S
    rw [← LinearMap.sum_repr_mul_repr_mul e e a b]
    simp only [Finsupp.sum]
    refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => ?_
    exact Submodule.smul_of_tower_mem _ _ (Submodule.smul_of_tower_mem _ _
      (Submodule.subset_span ⟨(i, j), rfl⟩))
  have : FiniteDimensional ℂ (Submodule.span ℂ S) := FiniteDimensional.span_of_finite ℂ hS
  exact Submodule.finiteDimensional_of_le hle

section Derivative

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

/-- **The right derivative of a matrix coefficient**: along `t ↦ h exp(t X)` the coefficient
`B(Ad(·) a, b)` has derivative `B(Ad(h)(X a - a X), b)` at `t = 0`. -/
theorem hasDerivAt_adCoeff (a b : 𝔸) (X : R.lieAlgebra) (h : G) :
    HasDerivAt (fun t : ℝ => R.adCoeff a b (h * R.exp (t • X)))
      (R.adCoeff ((X : 𝔸) * a - a * X) b h) 0 := by
  have hderiv (W : 𝔸) : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • W)) W 0 := by
    simpa only [zero_smul, NormedSpace.exp_zero, one_mul] using
      hasDerivAt_exp_smul_const W (0 : ℝ)
  have hψd : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • (X : 𝔸)) * a *
      NormedSpace.exp (t • -(X : 𝔸))) ((X : 𝔸) * a - a * X) 0 := by
    have h := ((hderiv (X : 𝔸)).mul_const a).fun_mul (hderiv (-(X : 𝔸)))
    simpa only [zero_smul, NormedSpace.exp_zero, one_mul, mul_one, mul_neg,
      ← sub_eq_add_neg] using h
  have e : ∀ t : ℝ, R.ad (R.exp (t • X)) a =
      NormedSpace.exp (t • (X : 𝔸)) * a * NormedSpace.exp (t • -(X : 𝔸)) := by
    intro t
    rw [R.ad_apply, R.toUnits_exp, coe_expUnit, coe_expUnit_inv, smul_neg]
    rfl
  let ψ : 𝔸 →ₗ[ℝ] ℂ := Complex.ofRealLI.toLinearMap.restrictScalars ℝ ∘ₗ
    ((LinearMap.trace ℝ 𝔸) ∘ₗ (LinearMap.mul ℝ 𝔸) ∘ₗ (LinearMap.mulRight ℝ b)) ∘ₗ R.ad h
  let L : 𝔸 →L[ℝ] ℂ := ⟨ψ, IsModuleTopology.continuous_of_linearMap ψ⟩
  have hL := L.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hψd
  have hfun : (fun t : ℝ => R.adCoeff a b (h * R.exp (t • X))) =
      L ∘ fun t : ℝ => NormedSpace.exp (t • (X : 𝔸)) * a * NormedSpace.exp (t • -(X : 𝔸)) := by
    funext t
    rw [Function.comp_apply, ← e t]
    simp only [adCoeff_apply, R.ad_mul]
    rfl
  rw [hfun]
  convert hL using 1
  rfl

end Derivative

/-- **The algebra of matrix coefficients**: the complex subalgebra of `G → ℂ` generated by the
coefficients `g ↦ B(Ad(g) a, b)`. -/
def adCoeffAlgebra : Subalgebra ℂ (G → ℂ) :=
  Algebra.adjoin ℂ (Set.range fun p : 𝔸 × 𝔸 => R.adCoeff p.1 p.2)

theorem adCoeff_mem_adCoeffAlgebra (a b : 𝔸) : R.adCoeff a b ∈ R.adCoeffAlgebra :=
  Algebra.subset_adjoin ⟨(a, b), rfl⟩

theorem adCoeffSpan_le_adCoeffAlgebra :
    R.adCoeffSpan ≤ Subalgebra.toSubmodule R.adCoeffAlgebra :=
  Submodule.span_le.mpr fun _ ⟨p, hp⟩ => hp ▸ R.adCoeff_mem_adCoeffAlgebra p.1 p.2

theorem adCoeffSpan_pow_le_adCoeffAlgebra (n : ℕ) :
    R.adCoeffSpan ^ n ≤ Subalgebra.toSubmodule R.adCoeffAlgebra := by
  induction n with
  | zero =>
    rw [pow_zero, Submodule.one_eq_range]
    rintro _ ⟨c, rfl⟩
    exact R.adCoeffAlgebra.algebraMap_mem c
  | succ n ih =>
    rw [pow_succ]
    refine Submodule.mul_le.mpr fun f hf g hg => ?_
    exact R.adCoeffAlgebra.mul_mem (ih hf) (R.adCoeffSpan_le_adCoeffAlgebra hg)

/-- The algebra of matrix coefficients is stable under left translation `f ↦ f(g⁻¹ ·)`. -/
theorem translate_mem_adCoeffAlgebra (g : G) {f : G → ℂ} (hf : f ∈ R.adCoeffAlgebra) :
    (fun x => f (g⁻¹ * x)) ∈ R.adCoeffAlgebra := by
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    obtain ⟨⟨a, b⟩, rfl⟩ := hf
    have : (fun x => R.adCoeff a b (g⁻¹ * x)) = R.adCoeff a (R.ad g b) :=
      funext fun x => R.adCoeff_inv_mul a b g x
    rw [this]
    exact R.adCoeff_mem_adCoeffAlgebra _ _
  | algebraMap c => exact R.adCoeffAlgebra.algebraMap_mem c
  | add f f' _ _ hf hf' => exact R.adCoeffAlgebra.add_mem hf hf'
  | mul f f' _ _ hf hf' => exact R.adCoeffAlgebra.mul_mem hf hf'

/-- **The algebra of matrix coefficients is closed under right derivatives** along the
one-parameter subgroups `t ↦ exp(t X)`, and its members are continuous. -/
theorem isRightDerivClosed_adCoeffAlgebra :
    IsRightDerivClosed (R.coverOneParameter (MonoidHom.id G))
      (R.adCoeffAlgebra : Set (G → ℂ)) := by
  intro f hf
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    obtain ⟨⟨a, b⟩, rfl⟩ := hf
    refine ⟨R.continuous_adCoeff a b, fun X => ⟨R.adCoeff ((X : 𝔸) * a - a * X) b,
      R.adCoeff_mem_adCoeffAlgebra _ _, fun h => ?_⟩⟩
    simp only [RealReductiveGroup.coverOneParameter, ParabolicPair.oneParameterLift_id_apply]
    exact R.hasDerivAt_adCoeff a b X h
  | algebraMap c =>
    exact ⟨continuous_const, fun X => ⟨0, zero_mem _, fun h => hasDerivAt_const _ _⟩⟩
  | add f f' _ _ hf hf' =>
    refine ⟨hf.1.add hf'.1, fun X => ?_⟩
    obtain ⟨d, hd, hdd⟩ := hf.2 X
    obtain ⟨d', hd', hdd'⟩ := hf'.2 X
    exact ⟨d + d', add_mem hd hd', fun h => (hdd h).add (hdd' h)⟩
  | mul f f' hfm hf'm hf hf' =>
    refine ⟨hf.1.mul hf'.1, fun X => ?_⟩
    obtain ⟨d, hd, hdd⟩ := hf.2 X
    obtain ⟨d', hd', hdd'⟩ := hf'.2 X
    refine ⟨d * f' + f * d', add_mem (mul_mem hd ?_) (mul_mem ?_ hd'), fun h => ?_⟩
    · exact hf'm
    · exact hfm
    · have := (hdd h).mul (hdd' h)
      simp only [ofAdd_zero, map_one, mul_one] at this
      exact this

theorem continuous_of_mem_adCoeffAlgebra {f : G → ℂ} (hf : f ∈ R.adCoeffAlgebra) :
    Continuous f :=
  (R.isRightDerivClosed_adCoeffAlgebra f hf).1

/-- Every member of the algebra of matrix coefficients is smooth along the one-parameter
subgroups. -/
theorem isSmoothAlong_of_mem_adCoeffAlgebra {f : G → ℂ} (hf : f ∈ R.adCoeffAlgebra) :
    IsSmoothAlong (R.coverOneParameter (MonoidHom.id G)) f :=
  R.isRightDerivClosed_adCoeffAlgebra.isSmoothAlong hf

end RealReductiveGroup

end Coefficients

end Langlands.RealReductive
