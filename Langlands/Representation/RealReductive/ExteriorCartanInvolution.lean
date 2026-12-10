import Langlands.Representation.RealReductive.ExteriorAdjointRepresentation

/-! # The Cartan involution on an adjoint exterior power -/

noncomputable section

open scoped TensorProduct
open Langlands.Archimedean

set_option autoImplicit false

universe u v

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
  [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup A G)

private theorem lieCartan_involutive : Function.Involutive R.lieCartan := by
  intro X
  apply Subtype.ext
  simp only [coe_lieCartan, map_neg, R.dagger.apply_apply, neg_neg]

private def lieCartanEquiv : R.lieAlgebra ≃ₗ⁅ℝ⁆ R.lieAlgebra :=
  { R.lieCartan with
    invFun := R.lieCartan
    left_inv := R.lieCartan_involutive
    right_inv := R.lieCartan_involutive
    map_lie' := fun {X Y} => by
      change -R.daggerLie ⁅X, Y⁆ = ⁅-R.daggerLie X, -R.daggerLie Y⁆
      rw [R.daggerLie_lie, neg_lie, lie_neg, neg_neg, lie_skew] }

/-- The complex-linear extension of the differential of the Cartan involution
is a Lie algebra automorphism. -/
def complexLieCartan : R.complexLieAlgebra ≃ₗ⁅ℂ⁆ R.complexLieAlgebra :=
  lieEquivBaseChange ℂ R.lieCartanEquiv

@[simp] theorem complexLieCartan_tmul (a : ℂ) (X : R.lieAlgebra) :
    R.complexLieCartan (a ⊗ₜ[ℝ] X) = a ⊗ₜ[ℝ] R.lieCartan X :=
  rfl

theorem complexLieCartan_involutive : Function.Involutive R.complexLieCartan := by
  intro X
  induction X using TensorProduct.inductionOn with
  | tmul a X => simp only [complexLieCartan_tmul, R.lieCartan_involutive X]
  | add X Y hX hY => simp only [map_add, hX, hY]

private theorem lieCartan_adjoint (g : G) (X : R.lieAlgebra) :
    R.lieCartan (R.adjoint g X) = R.adjoint (R.cartan g) (R.lieCartan X) := by
  apply Subtype.ext
  simp only [coe_lieCartan, coe_adjoint_apply, toUnits_cartan, ← map_inv R.cartanUnits,
    cartanUnits_val, inv_inv, R.dagger.map_mul, mul_neg, neg_mul, mul_assoc]

theorem complexLieCartan_adjoint (g : G) (X : R.complexLieAlgebra) :
    R.complexLieCartan (R.complexAdjoint g X) =
      R.complexAdjoint (R.cartan g) (R.complexLieCartan X) := by
  induction X using TensorProduct.inductionOn with
  | tmul a X => simp only [complexLieCartan_tmul, complexAdjoint_tmul, lieCartan_adjoint]
  | add X Y hX hY => simp only [map_add, hX, hY]

local notation "L" => R.complexLieAlgebra

/-- The exterior power of the complex-linear Cartan involution. -/
def exteriorCartan (q : ℕ) : Module.End ℂ (⋀[ℂ]^q L) :=
  exteriorPower.map q (R.complexLieCartan : L →ₗ[ℂ] L)

theorem exteriorCartan_involutive (q : ℕ) : Function.Involutive (R.exteriorCartan q) := by
  intro x
  let θ := (R.complexLieCartan : L →ₗ[ℂ] L)
  have h : θ.comp θ = LinearMap.id := LinearMap.ext R.complexLieCartan_involutive
  change ((exteriorPower.map q θ).comp (exteriorPower.map q θ)) x = x
  rw [← exteriorPower.map_comp, h, exteriorPower.map_id, LinearMap.id_apply]

theorem exteriorCartan_exteriorAdjoint (q : ℕ) (g : G) (x : ⋀[ℂ]^q L) :
    R.exteriorCartan q (R.exteriorAdjoint q g x) =
      R.exteriorAdjoint q (R.cartan g) (R.exteriorCartan q x) := by
  let θ := (R.complexLieCartan : L →ₗ[ℂ] L)
  let B (a : G) := (R.complexAdjointUnits a : Module.End ℂ L)
  have h : θ.comp (B g) = (B (R.cartan g)).comp θ :=
    LinearMap.ext (R.complexLieCartan_adjoint g)
  change ((exteriorPower.map q θ).comp (exteriorPower.map q (B g))) x =
    ((exteriorPower.map q (B (R.cartan g))).comp (exteriorPower.map q θ)) x
  rw [← exteriorPower.map_comp, ← exteriorPower.map_comp, h]

theorem exteriorCartan_exteriorAdjointLieHom (q : ℕ) (X : L) (x : ⋀[ℂ]^q L) :
    R.exteriorCartan q (R.exteriorAdjointLieHom q X x) =
      R.exteriorAdjointLieHom q (R.complexLieCartan X) (R.exteriorCartan q x) := by
  let θ := (R.complexLieCartan : L →ₗ[ℂ] L)
  let ad := LieAlgebra.ad ℂ L
  have h : θ.comp (ad X) = (ad (R.complexLieCartan X)).comp θ :=
    LinearMap.ext fun Y => (R.complexLieCartan).map_lie X Y
  exact LinearMap.congr_fun (exteriorPower_map_comp_derivation q θ _ _ h) x

end Langlands.RealReductive.RealReductiveGroup
