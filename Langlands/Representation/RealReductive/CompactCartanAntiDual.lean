import Langlands.Representation.RealReductive.InvariantIntegralPositiveSystemTransfer

/-! # The algebraic Hermitian dual of a complexified Lie module -/

noncomputable section
set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

open scoped TensorProduct ComplexConjugate

universe u v w

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)
  {V : Type w} [AddCommGroup V] [Module ℂ V]

local notation "L" => R.complexLieAlgebra
local notation "D" => V →ₗ⋆[ℂ] ℂ

theorem complexLieConj_bracket (X Y : L) :
    R.complexLieConj ⁅X, Y⁆ = ⁅R.complexLieConj X, R.complexLieConj Y⁆ := by
  induction X using TensorProduct.inductionOn with
  | add X Z hX hZ => rw [add_lie, map_add, hX, hZ, map_add, add_lie]
  | tmul a X =>
    induction Y using TensorProduct.inductionOn with
    | add Y Z hY hZ =>
      have ha (x y z : L) : ⁅x, y + z⁆ = ⁅x,y⁆ + ⁅x,z⁆ := lie_add x y z
      rw [ha, map_add, hY, hZ, map_add, ha]
    | tmul b Y =>
      rw [complexLieConj_tmul, complexLieConj_tmul, LieAlgebra.ExtendScalars.bracket_tmul,
        LieAlgebra.ExtendScalars.bracket_tmul, complexLieConj_tmul, map_mul]

variable (d : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V)

set_option maxHeartbeats 600000 in
/-- Contragredient action on conjugate-linear functionals. -/
def antiDualLieAction : L →ₗ⁅ℂ⁆ Module.End ℂ (D) where
  toFun X := {
    toFun f := -(f.comp (d (R.complexLieConj X)))
    map_add' f g := by ext x; simp [add_comm]
    map_smul' c f := by ext x; simp }
  map_add' X Y := by
    apply LinearMap.ext; intro f; apply LinearMap.ext; intro x
    change -f (d _ x) = -f (d _ x) + -f (d _ x)
    rw [map_add, map_add, LinearMap.add_apply, map_add, neg_add]
  map_smul' c X := by
    apply LinearMap.ext; intro f; apply LinearMap.ext; intro x
    change -f (d _ x) = c • -f (d _ x)
    rw [complexLieConj_smul, map_smul, LinearMap.smul_apply, map_smulₛₗ, Complex.conj_conj, smul_neg]
  map_lie' {X Y} := by
    apply LinearMap.ext; intro f; apply LinearMap.ext; intro x
    change -f (d (R.complexLieConj ⁅X, Y⁆) x) =
      - -f (d (R.complexLieConj Y) (d (R.complexLieConj X) x)) -
      - -f (d (R.complexLieConj X) (d (R.complexLieConj Y) x))
    rw [complexLieConj_bracket, LieHom.map_lie, LieRing.of_associative_ring_bracket,
      LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, map_sub, neg_neg, neg_neg, neg_sub]

@[simp] theorem antiDualLieAction_apply (X : L) (f : D) (x : V) :
    R.antiDualLieAction d X f x = -f (d (R.complexLieConj X) x) := rfl

/-- A Hermitian pairing contravariant for conjugation with a minus sign. -/
def IsInvariantHermitian (B : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) : Prop :=
  (∀ x y, conj (B x y) = B y x) ∧
  ∀ (X : L) x y, B (d X x) y = -B x (d (R.complexLieConj X) y)

variable (B : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ)

/-- Hermitian part of a sesquilinear pairing, linear in the first variable. -/
def hermitianAverage : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ where
  toFun x := {
    toFun y := (B x y + conj (B y x)) / 2
    map_add' y z := by simp; ring
    map_smul' c y := by simp; ring }
  map_add' x y := by ext z; simp; ring
  map_smul' c x := by ext y; simp; ring

@[simp] theorem hermitianAverage_apply (x y : V) :
    hermitianAverage B x y = (B x y + conj (B y x)) / 2 := rfl

theorem isInvariantHermitian_hermitianAverage
    (hB : ∀ X x, B (d X x) = R.antiDualLieAction d X (B x)) :
    R.IsInvariantHermitian d (hermitianAverage B) := by
  constructor
  · intro x y
    simp [add_comm, map_ofNat]
  · intro X x y
    rw [hermitianAverage_apply, hermitianAverage_apply, hB, hB, antiDualLieAction_apply,
      antiDualLieAction_apply, complexLieConj_complexLieConj, map_neg]
    ring

end Langlands.RealReductive.RealReductiveGroup
