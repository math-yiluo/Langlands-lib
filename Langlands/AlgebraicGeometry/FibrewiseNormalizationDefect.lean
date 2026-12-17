import Langlands.AlgebraicGeometry.EquivariantNormalizationDefect
import Langlands.AlgebraicGeometry.CurveNormalization
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# The equivariant normalization defect on the geometric fibres of a family

For a morphism of schemes `f : Y ⟶ U` with a group `Γ` acting on `Y` over `U`, and an action
`κ` of `Γ` on a lattice `L`, this file assigns to every geometric point `ā : Spec K ⟶ U` the
equivariant defect `dim_K (𝔱_K ⊗_K H⁰(Y_ā, ξ_* 𝒪_Z / 𝒪_{Y_ā}))^Γ` of a normalization
`ξ : Z ⟶ Y_ā` of the fibre, where `𝔱_K = Hom_K(K ⊗_ℤ L, K)` carries the contragredient action.

For the cameral curves of the Hitchin fibration, `L` the character lattice and `Γ` the Weyl group,
this is the function `a ↦ δ_a` of Ngô, *Le lemme fondamental pour les algèbres de Lie*,
Corollaire 4.9.4 (printed p. 70) and §5.6 (printed p. 100).
-/

noncomputable section

universe u v w

open CategoryTheory Limits AlgebraicGeometry
open scoped TensorProduct

namespace Langlands.AlgebraicGeometry

section Toral

variable (K : Type u) [Field K] {Γ : Type v} [Group Γ] {L : Type w} [AddCommGroup L]

/-- The contragredient action on `Hom_K(K ⊗_ℤ L, K)` of an action on a lattice `L`: the element
`g` acts by the dual of the base change of `κ g⁻¹`. When `L` is the character lattice of a split
torus this is the action on its Lie algebra. -/
def dualLatticeAction (κ : Γ →* (L ≃ₗ[ℤ] L)) :
    Γ →* (Module.Dual K (K ⊗[ℤ] L) ≃ₗ[K] Module.Dual K (K ⊗[ℤ] L)) where
  toFun g := ((κ g⁻¹).baseChange ℤ K L L).dualMap
  map_one' := by
    rw [inv_one, map_one, LinearEquiv.baseChange_one]
    rfl
  map_mul' g h := by
    rw [mul_inv_rev, map_mul, LinearEquiv.baseChange_mul]
    rfl

theorem dualLatticeAction_apply (κ : Γ →* (L ≃ₗ[ℤ] L)) (g : Γ) (v : Module.Dual K (K ⊗[ℤ] L))
    (x : L) : dualLatticeAction K κ g v (1 ⊗ₜ[ℤ] x) = v (1 ⊗ₜ[ℤ] κ g⁻¹ x) := by
  change v (((κ g⁻¹).baseChange ℤ K L L) (1 ⊗ₜ[ℤ] x)) = _
  rw [LinearEquiv.baseChange_tmul]

end Toral

section Fibre

variable {U Y : Scheme.{u}} (f : Y ⟶ U) {Γ : Type v} [Group Γ] (ρ : Γ →* Aut (Over.mk f))
  (K : Type u) [Field K] (a : Spec (CommRingCat.of K) ⟶ U)

/-- The action of `Γ` on the fibre `Y ×_U Spec K` of `f` at `a`, obtained by base change of the
action over `U`. -/
def fibreAction : Γ →* Aut (pullback f a) :=
  ((Over.forget _).mapAut ((Over.pullback a).obj (Over.mk f))).comp
    (((Over.pullback a).mapAut (Over.mk f)).comp ρ)

/-- The action on the fibre is by automorphisms over `Spec K`. -/
@[reassoc (attr := simp)]
theorem fibreAction_hom (g : Γ) :
    (fibreAction f ρ K a g).asIso.hom ≫ pullback.snd f a = pullback.snd f a :=
  Over.w ((Over.pullback a).map (ρ g).asIso.hom)

/-- The action on the fibre commutes with the projection to `Y`. -/
@[reassoc]
theorem fibreAction_fst (g : Γ) :
    (fibreAction f ρ K a g).asIso.hom ≫ pullback.fst f a =
      pullback.fst f a ≫ (ρ g).asIso.hom.left := by
  change pullback.lift (pullback.fst f a ≫ (ρ g).asIso.hom.left) (pullback.snd f a) _ ≫
    pullback.fst f a = _
  exact pullback.lift_fst _ _ _

end Fibre

section Defect

variable {U Y : Scheme.{u}} (f : Y ⟶ U) {Γ : Type v} [Group Γ] (ρ : Γ →* Aut (Over.mk f))
  {L : Type w} [AddCommGroup L] (κ : Γ →* (L ≃ₗ[ℤ] L))

/-- The values `dim_K (Hom_K(K ⊗_ℤ L, K) ⊗_K H⁰(Y_a, ξ_* 𝒪_Z / 𝒪_{Y_a}))^Γ` taken over all
normalizations `ξ : Z ⟶ Y_a` of the fibre `Y_a = Y ×_U Spec K` and all lifts `σ` of the action
of `Γ` on `Y_a` to `Z`. -/
def fibreNormalizationDefects (K : Type u) [Field K] (a : Spec (CommRingCat.of K) ⟶ U) :
    Set ℕ :=
  {n | ∃ (Z : Scheme.{u}) (ξ : Z ⟶ pullback f a), IsCurveNormalization ξ ∧
    ∃ (σ : Γ →* Aut Z) (hσ : ∀ g : Γ, (σ g).asIso.hom ≫ ξ = ξ ≫ (fibreAction f ρ K a g).asIso.hom),
      n = equivariantNormalizationDefect K (pullback.snd f a) ξ (fibreAction f ρ K a) σ hσ
        (fibreAction_hom f ρ K a) (dualLatticeAction K κ)}

/-- The fibrewise equivariant normalization defect at `a : Spec K ⟶ U`: the least element of
`fibreNormalizationDefects`, and `0` if the fibre has no normalization with a lifted action.
For a reduced Noetherian fibre the normalization and the lift of the action are unique up to
unique isomorphism, so the set has at most one element; this is not proved here. -/
def fibrewiseNormalizationDefect (K : Type u) [Field K] (a : Spec (CommRingCat.of K) ⟶ U) : ℕ :=
  sInf (fibreNormalizationDefects f ρ κ K a)

end Defect

end Langlands.AlgebraicGeometry
