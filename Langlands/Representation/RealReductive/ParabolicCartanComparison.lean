import Langlands.Representation.RealReductive.ParabolicInductionParameters
import Langlands.Representation.RealReductive.ParabolicLeviEvaluation

/-! # The Cartan inclusions and projections for a parabolic pair -/

set_option autoImplicit false

noncomputable section

open Langlands.Algebra Langlands.Algebra.LieCentralRadical
open scoped TensorProduct

universe u v

namespace Langlands.RealReductive.ParabolicPair

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)
  {T : LieSubalgebra ℝ P.zeroLevi.lieAlgebra} {H : LieSubalgebra ℝ R.lieAlgebra}
  (e : (P.splitPart × T) ≃ₗ[ℝ] H) (hz : ZeroLeviLieAlgebraStatement.{u, v})

local notation "HC" => complexifiedLieSubalgebra H
local notation "TC" => complexifiedLieSubalgebra T

/-- Inclusion of the zero-Levi complex Cartan in the ambient complex Cartan. -/
def cartanZeroLeviInclusion : TC →ₗ[ℂ] HC :=
  (complexifiedLieSubalgebraEquiv H).toLinearEquiv.toLinearMap.comp
    (((e.toLinearMap.comp (LinearMap.inr ℝ P.splitPart T)).baseChange ℂ).comp
      (complexifiedLieSubalgebraEquiv T).symm.toLinearEquiv.toLinearMap)

/-- Projection of the ambient complex Cartan onto the zero-Levi complex Cartan. -/
def cartanZeroLeviProjection : HC →ₗ[ℂ] TC :=
  (complexifiedLieSubalgebraEquiv T).toLinearEquiv.toLinearMap.comp
    ((((LinearMap.snd ℝ P.splitPart T).comp e.symm.toLinearMap).baseChange ℂ).comp
      (complexifiedLieSubalgebraEquiv H).symm.toLinearEquiv.toLinearMap)

/-- Inclusion of the ambient complex Cartan into the complex Levi. -/
def cartanLeviInclusion : HC →ₗ[ℂ] (ℂ ⊗[ℝ] P.leviLieSubalgebra) :=
  (((P.splitLeviInclusion.coprod ((P.zeroLeviToLevi hz).toLinearMap.comp T.incl.toLinearMap)).comp
    e.symm.toLinearMap).baseChange ℂ).comp
      (complexifiedLieSubalgebraEquiv H).symm.toLinearEquiv.toLinearMap

theorem cartanZeroLeviInclusion_tmul (c : ℂ) (t : T) :
    P.cartanZeroLeviInclusion e (complexifiedLieSubalgebraEquiv T (c ⊗ₜ[ℝ] t)) =
      complexifiedLieSubalgebraEquiv H (c ⊗ₜ[ℝ] e (0, t)) := by
  simp only [cartanZeroLeviInclusion, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LieEquiv.coe_toLinearEquiv, LieEquiv.symm_apply_apply, LinearMap.baseChange_tmul,
    LinearMap.inr_apply]

theorem cartanZeroLeviProjection_tmul (c : ℂ) (a : P.splitPart) (t : T) :
    P.cartanZeroLeviProjection e (complexifiedLieSubalgebraEquiv H (c ⊗ₜ[ℝ] e (a, t))) =
      complexifiedLieSubalgebraEquiv T (c ⊗ₜ[ℝ] t) := by
  simp only [cartanZeroLeviProjection, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LieEquiv.coe_toLinearEquiv, LieEquiv.symm_apply_apply, LinearMap.baseChange_tmul,
    LinearEquiv.symm_apply_apply, LinearMap.snd_apply]

theorem cartanLeviInclusion_tmul (c : ℂ) (a : P.splitPart) (t : T) :
    P.cartanLeviInclusion e hz (complexifiedLieSubalgebraEquiv H (c ⊗ₜ[ℝ] e (a, t))) =
      (c ⊗ₜ[ℝ] (P.splitLeviInclusion a + P.zeroLeviToLevi hz (t : P.zeroLevi.lieAlgebra))) := by
  simp only [cartanLeviInclusion, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LieEquiv.coe_toLinearEquiv, LieEquiv.symm_apply_apply, LinearMap.baseChange_tmul,
    LinearEquiv.symm_apply_apply, LinearMap.coprod_apply, LieHom.coe_toLinearMap,
    LieSubalgebra.coe_incl]

@[simp] theorem cartanZeroLeviProjection_inclusion (t : TC) :
    P.cartanZeroLeviProjection e (P.cartanZeroLeviInclusion e t) = t := by
  obtain ⟨x, rfl⟩ := (complexifiedLieSubalgebraEquiv T).surjective t
  induction x using TensorProduct.inductionOn with
  | tmul c t =>
    simp only [LieEquiv.coe_toLieHom, P.cartanZeroLeviInclusion_tmul, P.cartanZeroLeviProjection_tmul]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The parabolic regular element in the complex Cartan. -/
def cartanRegularElement : HC :=
  complexifiedLieSubalgebraEquiv H (1 ⊗ₜ[ℝ] e (P.regularElement, 0))

theorem cartanRegularElement_coe
    (he : ∀ (a : P.splitPart) (t : T), ((e (a, t) : R.lieAlgebra) : 𝔸) =
      (a : 𝔸) + ((t : P.zeroLevi.lieAlgebra) : 𝔸)) :
    (P.cartanRegularElement e : R.complexLieAlgebra) = 1 ⊗ₜ[ℝ] P.regularLie := by
  have h : (e (P.regularElement, 0) : R.lieAlgebra) = P.regularLie := by
    apply Subtype.ext
    change ((e (P.regularElement, 0) : R.lieAlgebra) : 𝔸) = (P.regularElement : 𝔸)
    simpa only [ZeroMemClass.coe_zero, add_zero] using he P.regularElement 0
  change (1 : ℂ) ⊗ₜ[ℝ] (e (P.regularElement, 0) : R.lieAlgebra) = _
  rw [h]

@[simp] theorem cartanZeroLeviProjection_regularElement :
    P.cartanZeroLeviProjection e (P.cartanRegularElement e) = 0 := by
  simp only [cartanRegularElement, P.cartanZeroLeviProjection_tmul, TensorProduct.tmul_zero, map_zero]

theorem complexLeviInclusion_cartanLeviInclusion
    (he : ∀ (a : P.splitPart) (t : T), ((e (a, t) : R.lieAlgebra) : 𝔸) =
      (a : 𝔸) + ((t : P.zeroLevi.lieAlgebra) : 𝔸)) (h : HC) :
    P.complexLeviInclusion (P.cartanLeviInclusion e hz h) = (h : R.complexLieAlgebra) := by
  obtain ⟨x, rfl⟩ := (complexifiedLieSubalgebraEquiv H).surjective h
  induction x using TensorProduct.inductionOn with
  | tmul c x =>
    obtain ⟨⟨a, t⟩, rfl⟩ := e.surjective x
    simp only [LieEquiv.coe_toLieHom, P.cartanLeviInclusion_tmul]
    change (c ⊗ₜ[ℝ] P.leviInclusion (P.splitLeviInclusion a + P.zeroLeviToLevi hz t)) =
      c ⊗ₜ[ℝ] (e (a, t) : R.lieAlgebra)
    congr 1
    exact Subtype.ext (he a t).symm
  | add x y hx hy => simp only [map_add, AddMemClass.coe_add, hx, hy]

@[simp] theorem leviSplitProjection_splitLeviInclusion (a : P.splitPart) :
    P.leviSplitProjection (P.splitLeviInclusion a) = a :=
  Subtype.ext (P.splitProj_of_mem a.prop)

@[simp] theorem leviZeroProjection_splitLeviInclusion (a : P.splitPart) :
    P.leviZeroProjection hz (P.splitLeviInclusion a) = 0 := by
  apply Subtype.ext
  change (a : 𝔸) - P.splitProj a = 0
  rw [P.splitProj_of_mem a.prop, sub_self]

theorem complexLeviZeroProjection_cartanLeviInclusion (h : HC) :
    baseChangeHom (K := ℂ) (P.leviZeroProjection hz) (P.cartanLeviInclusion e hz h) =
      (P.cartanZeroLeviProjection e h : P.zeroLevi.complexLieAlgebra) := by
  obtain ⟨x, rfl⟩ := (complexifiedLieSubalgebraEquiv H).surjective h
  induction x using TensorProduct.inductionOn with
  | tmul c x =>
    obtain ⟨⟨a, t⟩, rfl⟩ := e.surjective x
    simp only [LieEquiv.coe_toLieHom, P.cartanLeviInclusion_tmul, P.cartanZeroLeviProjection_tmul,
      baseChangeHom_tmul, map_add,
      P.leviZeroProjection_splitLeviInclusion, P.leviZeroProjection_zeroLevi, zero_add]
    rfl
  | add x y hx hy => simp only [map_add, AddMemClass.coe_add, hx, hy]

/-- Inclusion of the complex zero Levi in the ambient complex Lie algebra. -/
def complexZeroLeviInclusion : P.zeroLevi.complexLieAlgebra →ₗ⁅ℂ⁆ R.complexLieAlgebra :=
  baseChangeHom (K := ℂ) (P.zeroLeviInclusion hz)

theorem complexZeroLeviInclusion_injective : Function.Injective (P.complexZeroLeviInclusion hz) :=
  Module.Flat.lTensor_preserves_injective_linearMap (P.zeroLeviInclusion hz).toLinearMap
    (fun _ _ h => Subtype.ext (congrArg (fun x : R.lieAlgebra => (x : 𝔸)) h))

theorem complexZeroLeviInclusion_cartan (t : TC)
    (he : ∀ (a : P.splitPart) (t : T), ((e (a, t) : R.lieAlgebra) : 𝔸) =
      (a : 𝔸) + ((t : P.zeroLevi.lieAlgebra) : 𝔸)) :
    P.complexZeroLeviInclusion hz (t : P.zeroLevi.complexLieAlgebra) =
      (P.cartanZeroLeviInclusion e t : R.complexLieAlgebra) := by
  obtain ⟨x, rfl⟩ := (complexifiedLieSubalgebraEquiv T).surjective t
  induction x using TensorProduct.inductionOn with
  | tmul c t =>
    simp only [LieEquiv.coe_toLieHom, P.cartanZeroLeviInclusion_tmul]
    change (c ⊗ₜ[ℝ] P.zeroLeviInclusion hz t) = c ⊗ₜ[ℝ] (e (0, t) : R.lieAlgebra)
    congr 1
    apply Subtype.ext
    change ((t : P.zeroLevi.lieAlgebra) : 𝔸) = ((e (0, t) : R.lieAlgebra) : 𝔸)
    simpa only [ZeroMemClass.coe_zero, zero_add] using (he 0 t).symm
  | add x y hx hy => simp only [map_add, AddMemClass.coe_add, hx, hy]

theorem complexLeviInclusion_zeroLevi (z : P.zeroLevi.complexLieAlgebra) :
    P.complexLeviInclusion (baseChangeHom (K := ℂ) (P.zeroLeviToLevi hz) z) =
      P.complexZeroLeviInclusion hz z := by
  induction z using TensorProduct.inductionOn with
  | tmul c z => rfl
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The bracket in the Levi takes values in the zero Levi factor. -/
theorem lie_complexLeviInclusion (x y : ℂ ⊗[ℝ] P.leviLieSubalgebra) :
    ⁅P.complexLeviInclusion x, P.complexLeviInclusion y⁆ =
      P.complexZeroLeviInclusion hz
        ⁅baseChangeHom (K := ℂ) (P.leviZeroProjection hz) x,
          baseChangeHom (K := ℂ) (P.leviZeroProjection hz) y⁆ := by
  have hr (x y : P.leviLieSubalgebra) :
      ⁅P.leviInclusion x, P.leviInclusion y⁆ =
        P.zeroLeviInclusion hz ⁅P.leviZeroProjection hz x, P.leviZeroProjection hz y⁆ := by
    rw [← LieHom.map_lie, P.leviInclusion_eq_split_add_zero hz, P.leviSplitProjection_lie,
      map_zero, zero_add, LieHom.map_lie]
  induction x using TensorProduct.inductionOn with
  | tmul c x =>
    induction y using TensorProduct.inductionOn with
    | tmul d y =>
      simp only [complexLeviInclusion, complexZeroLeviInclusion, baseChangeHom_tmul,
        LieAlgebra.ExtendScalars.bracket_tmul, hr]
    | add y z hy hz' =>
      simp only [map_add, lie_add]
      exact (lie_add (P.complexLeviInclusion (c ⊗ₜ[ℝ] x))
        (P.complexLeviInclusion y) (P.complexLeviInclusion z)).trans (congrArg₂ (· + ·) hy hz')
  | add x z hx hz' => simp only [map_add, add_lie, hx, hz']

theorem lie_cartan_complexZeroLeviInclusion
    (he : ∀ (a : P.splitPart) (t : T), ((e (a, t) : R.lieAlgebra) : 𝔸) =
      (a : 𝔸) + ((t : P.zeroLevi.lieAlgebra) : 𝔸))
    (h : HC) (z : P.zeroLevi.complexLieAlgebra) :
    ⁅(h : R.complexLieAlgebra), P.complexZeroLeviInclusion hz z⁆ =
      P.complexZeroLeviInclusion hz ⁅(P.cartanZeroLeviProjection e h : P.zeroLevi.complexLieAlgebra), z⁆ := by
  have hproj : baseChangeHom (K := ℂ) (P.leviZeroProjection hz)
      (baseChangeHom (K := ℂ) (P.zeroLeviToLevi hz) z) = z := by
    induction z using TensorProduct.inductionOn with
    | tmul c x => simp only [baseChangeHom_tmul, P.leviZeroProjection_zeroLevi]
    | add x y hx hy => simp only [map_add, hx, hy]
  rw [← P.complexLeviInclusion_cartanLeviInclusion e hz he h,
    ← P.complexLeviInclusion_zeroLevi hz z, P.lie_complexLeviInclusion hz,
    P.complexLeviZeroProjection_cartanLeviInclusion, hproj]

end Langlands.RealReductive.ParabolicPair
