import Langlands.Shimura.Unitary.Adelic
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Lie.Subalgebra

/-!
# The Lie algebra of a similitude group

For an algebra involution `τ` of an `S`-algebra `B`, the tangent space at `(1, 1)` of the
equation `x τ(x) = c` defining the similitude group
`τ.similitudes = {(x, c) ∈ Bˣ × Sˣ : x τ(x) = c}` consists of the pairs `(X, c) ∈ B × S` with
`X + τ(X) = c · 1`. This file works with its image under `(X, c) ↦ X`,
`𝔤 = {X ∈ B : X + τ(X) ∈ S · 1}`, with the commutator bracket. When `S → B` is injective, `c`
is determined by `X`, the projection is a bijection, and `𝔤` is the Lie algebra of the
similitude group (this is the case for the real points of a similitude group of a nonzero
`ℚ`-algebra); in general the projection has kernel `{(0, c) : c · 1 = 0}`. This file defines
`𝔤` as a Lie subalgebra of `B` (`AlgebraInvolution.similitudeLieAlgebra`), the adjoint action
`Ad(g) X = g X g⁻¹` of the
similitude group on it by Lie algebra automorphisms (`AlgebraInvolution.similitudeAdjoint`), and,
when `S → B` is injective, the differential of the multiplier, `X ↦ c` with `X + τ(X) = c · 1`
(`AlgebraInvolution.lieMultiplier`). For the similitude group `σ.Points S` of an involution `σ` of
an `R`-algebra `A` over a commutative `R`-algebra `S`, take `τ = σ.baseChange S` and
`B = S ⊗_R A` (`AlgebraInvolution.pointsAdjoint`). See `SimilitudeLieAlgebra.md`.
-/

noncomputable section

open scoped TensorProduct

set_option autoImplicit false

universe u v w

namespace Langlands.Shimura.AlgebraInvolution

attribute [local instance 100] LieRing.ofAssociativeRing

section Generic

variable {S : Type u} {B : Type v} [CommRing S] [Ring B] [Algebra S B]
variable (τ : AlgebraInvolution S B)

theorem apply_sub' (a b : B) : τ (a - b) = τ a - τ b :=
  τ.linear.map_sub a b

/-- An element `X` with `X + τ(X) = c · 1` has `τ(X) = c · 1 - X`. -/
theorem apply_eq_sub_of_add_eq {X : B} {c : S} (hX : X + τ X = algebraMap S B c) :
    τ X = algebraMap S B c - X :=
  eq_sub_of_add_eq' hX

/-- The commutator of two elements `X, Y` with `X + τ(X)` and `Y + τ(Y)` scalar satisfies
`[X, Y] + τ([X, Y]) = 0`. -/
theorem commutator_add_apply {X Y : B} {c d : S}
    (hc : X + τ X = algebraMap S B c) (hd : Y + τ Y = algebraMap S B d) :
    (X * Y - Y * X) + τ (X * Y - Y * X) = 0 := by
  rw [τ.apply_sub', τ.apply_mul, τ.apply_mul, τ.apply_eq_sub_of_add_eq hc,
    τ.apply_eq_sub_of_add_eq hd]
  have hcd : algebraMap S B c * algebraMap S B d = algebraMap S B d * algebraMap S B c := by
    rw [← _root_.map_mul, ← _root_.map_mul, mul_comm]
  have hdX : algebraMap S B d * X = X * algebraMap S B d := Algebra.commutes d X
  have hcY : algebraMap S B c * Y = Y * algebraMap S B c := Algebra.commutes c Y
  simp only [sub_mul, mul_sub]
  rw [hcd, hdX, hcY]
  abel

/-- **The Lie algebra of the similitude group**, in its algebra coordinate:
`𝔤 = {X ∈ B : X + τ(X) ∈ S · 1}`, a Lie subalgebra of `B` under the commutator. It is the image
under `(X, c) ↦ X` of the tangent space `{(X, c) : X + τ(X) = c · 1}` at `(1, 1)`, and is
isomorphic to that tangent space when `S → B` is injective. -/
def similitudeLieAlgebra : LieSubalgebra S B where
  carrier := {X | ∃ c : S, X + τ X = algebraMap S B c}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro X Y ⟨c, hc⟩ ⟨d, hd⟩
    refine ⟨c + d, ?_⟩
    rw [_root_.map_add, _root_.map_add, ← hc, ← hd]
    abel
  smul_mem' := by
    rintro a X ⟨c, hc⟩
    refine ⟨a * c, ?_⟩
    rw [τ.apply_smul, ← smul_add, hc, _root_.map_mul, Algebra.smul_def]
  lie_mem' := by
    rintro X Y ⟨c, hc⟩ ⟨d, hd⟩
    refine ⟨0, ?_⟩
    rw [LieRing.of_associative_ring_bracket, _root_.map_zero]
    exact τ.commutator_add_apply hc hd

theorem mem_similitudeLieAlgebra_iff (X : B) :
    X ∈ τ.similitudeLieAlgebra ↔ ∃ c : S, X + τ X = algebraMap S B c :=
  Iff.rfl

section Adjoint

variable {τ}

/-- For a similitude `g` with multiplier `c`, `τ(g) = c g⁻¹`. -/
theorem apply_of_mem_similitudes (g : τ.similitudes) :
    τ (g.1.1 : B) = (g.1.2 : S) • ((g.1.1⁻¹ : Bˣ) : B) := by
  have hg : (g.1.1 : B) * τ (g.1.1 : B) = algebraMap S B (g.1.2 : S) :=
    (τ.mem_similitudes_iff g.1).mp g.2
  rw [Algebra.smul_def, Algebra.commutes, ← hg, ← mul_assoc, Units.inv_mul, one_mul]

/-- For a similitude `g` with multiplier `c`, `τ(g⁻¹) = c⁻¹ g`. -/
theorem apply_inv_of_mem_similitudes (g : τ.similitudes) :
    τ ((g.1.1⁻¹ : Bˣ) : B) = ((g.1.2⁻¹ : Sˣ) : S) • (g.1.1 : B) := by
  have hinv : τ ((g.1.1⁻¹ : Bˣ) : B) * τ (g.1.1 : B) = 1 := by
    rw [← τ.apply_mul, Units.mul_inv, τ.apply_one]
  have h2 : τ (g.1.1 : B) * (((g.1.2⁻¹ : Sˣ) : S) • (g.1.1 : B)) = 1 := by
    rw [apply_of_mem_similitudes, smul_mul_assoc, mul_smul_comm, smul_smul, Units.mul_inv,
      one_smul, Units.inv_mul]
  calc τ ((g.1.1⁻¹ : Bˣ) : B)
      = τ ((g.1.1⁻¹ : Bˣ) : B) * (τ (g.1.1 : B) * (((g.1.2⁻¹ : Sˣ) : S) • (g.1.1 : B))) := by
        rw [h2, mul_one]
    _ = ((g.1.2⁻¹ : Sˣ) : S) • (g.1.1 : B) := by
        rw [← mul_assoc, hinv, one_mul]

/-- `τ(g X g⁻¹) = g τ(X) g⁻¹` for a similitude `g`. -/
theorem apply_conj_of_mem_similitudes (g : τ.similitudes) (X : B) :
    τ ((g.1.1 : B) * X * ((g.1.1⁻¹ : Bˣ) : B)) = (g.1.1 : B) * τ X * ((g.1.1⁻¹ : Bˣ) : B) := by
  rw [τ.apply_mul, τ.apply_mul, apply_inv_of_mem_similitudes, apply_of_mem_similitudes]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, Units.mul_inv, one_smul, mul_assoc]

/-- The adjoint action preserves the Lie algebra: if `X + τ(X) = c · 1` then
`g X g⁻¹ + τ(g X g⁻¹) = c · 1`. -/
theorem conj_mem_similitudeLieAlgebra (g : τ.similitudes) {X : B}
    (hX : X ∈ τ.similitudeLieAlgebra) :
    (g.1.1 : B) * X * ((g.1.1⁻¹ : Bˣ) : B) ∈ τ.similitudeLieAlgebra := by
  obtain ⟨c, hc⟩ := hX
  refine ⟨c, ?_⟩
  rw [apply_conj_of_mem_similitudes, ← add_mul, ← mul_add, hc, ← Algebra.commutes c, mul_assoc,
    Units.mul_inv, mul_one]

variable (τ)

/-- **The adjoint action** `Ad(g) X = g X g⁻¹` of the similitude group on its Lie algebra. -/
def similitudeAdjoint : τ.similitudes →* Module.End S τ.similitudeLieAlgebra where
  toFun g :=
    { toFun := fun X => ⟨(g.1.1 : B) * X * ((g.1.1⁻¹ : Bˣ) : B),
        conj_mem_similitudeLieAlgebra g X.2⟩
      map_add' := fun X Y => by
        apply Subtype.ext
        change (g.1.1 : B) * ((X : B) + Y) * ((g.1.1⁻¹ : Bˣ) : B) =
          (g.1.1 : B) * X * ((g.1.1⁻¹ : Bˣ) : B) + (g.1.1 : B) * Y * ((g.1.1⁻¹ : Bˣ) : B)
        rw [mul_add, add_mul]
      map_smul' := fun a X => by
        apply Subtype.ext
        change (g.1.1 : B) * (a • (X : B)) * ((g.1.1⁻¹ : Bˣ) : B) =
          a • ((g.1.1 : B) * X * ((g.1.1⁻¹ : Bˣ) : B))
        rw [mul_smul_comm, smul_mul_assoc] }
  map_one' := by
    apply LinearMap.ext
    intro X
    apply Subtype.ext
    change ((1 : Bˣ) : B) * X * ((1⁻¹ : Bˣ) : B) = X
    simp
  map_mul' g h := by
    apply LinearMap.ext
    intro X
    apply Subtype.ext
    change (((g.1.1 * h.1.1 : Bˣ)) : B) * X * (((g.1.1 * h.1.1)⁻¹ : Bˣ) : B) =
      (g.1.1 : B) * ((h.1.1 : B) * X * ((h.1.1⁻¹ : Bˣ) : B)) * ((g.1.1⁻¹ : Bˣ) : B)
    rw [mul_inv_rev, Units.val_mul, Units.val_mul]
    simp only [mul_assoc]

@[simp] theorem similitudeAdjoint_apply_coe (g : τ.similitudes)
    (X : τ.similitudeLieAlgebra) :
    ((τ.similitudeAdjoint g X : τ.similitudeLieAlgebra) : B) =
      (g.1.1 : B) * X * ((g.1.1⁻¹ : Bˣ) : B) :=
  rfl

/-- `Ad(g)` is a Lie algebra automorphism: `Ad(g) ⁅X, Y⁆ = ⁅Ad(g) X, Ad(g) Y⁆`. -/
theorem similitudeAdjoint_lie (g : τ.similitudes) (X Y : τ.similitudeLieAlgebra) :
    τ.similitudeAdjoint g ⁅X, Y⁆ = ⁅τ.similitudeAdjoint g X, τ.similitudeAdjoint g Y⁆ := by
  apply Subtype.ext
  change (g.1.1 : B) * ((X : B) * Y - Y * X) * ((g.1.1⁻¹ : Bˣ) : B) =
    ((g.1.1 : B) * X * ((g.1.1⁻¹ : Bˣ) : B)) * ((g.1.1 : B) * Y * ((g.1.1⁻¹ : Bˣ) : B)) -
      ((g.1.1 : B) * Y * ((g.1.1⁻¹ : Bˣ) : B)) * ((g.1.1 : B) * X * ((g.1.1⁻¹ : Bˣ) : B))
  have h1 : ((g.1.1⁻¹ : Bˣ) : B) * (g.1.1 : B) = 1 := Units.inv_mul _
  simp only [mul_sub, sub_mul, mul_assoc]
  rw [← mul_assoc ((g.1.1⁻¹ : Bˣ) : B) (g.1.1 : B), h1, one_mul,
    ← mul_assoc ((g.1.1⁻¹ : Bˣ) : B) (g.1.1 : B), h1, one_mul]

end Adjoint

section Multiplier

variable {τ}

/-- When `S → B` is injective, the scalar `c` with `X + τ(X) = c · 1` is unique. -/
theorem similitudeLieAlgebra_scalar_unique (hS : Function.Injective (algebraMap S B))
    {X : B} {c d : S} (hc : X + τ X = algebraMap S B c)
    (hd : X + τ X = algebraMap S B d) : c = d :=
  hS (hc.symm.trans hd)

/-- The scalar `c` with `X + τ(X) = c · 1`, chosen for an element of the Lie algebra. -/
def lieScalar {X : B} (hX : X ∈ τ.similitudeLieAlgebra) : S :=
  Classical.choose hX

theorem add_apply_eq_lieScalar {X : B} (hX : X ∈ τ.similitudeLieAlgebra) :
    X + τ X = algebraMap S B (lieScalar hX) :=
  Classical.choose_spec hX

variable (τ)

/-- **The differential of the multiplier**: for `X ∈ 𝔤`, the scalar `c` with
`X + τ(X) = c · 1`, when `S → B` is injective. -/
def lieMultiplier (hS : Function.Injective (algebraMap S B)) :
    τ.similitudeLieAlgebra →ₗ[S] S where
  toFun X := lieScalar X.2
  map_add' X Y := by
    refine similitudeLieAlgebra_scalar_unique hS (add_apply_eq_lieScalar (X + Y).2) ?_
    change ((X : B) + Y) + τ ((X : B) + Y) = _
    rw [τ.apply_add, _root_.map_add, ← add_apply_eq_lieScalar X.2,
      ← add_apply_eq_lieScalar Y.2]
    abel
  map_smul' a X := by
    refine similitudeLieAlgebra_scalar_unique hS (add_apply_eq_lieScalar (a • X).2) ?_
    change a • (X : B) + τ (a • (X : B)) = _
    rw [τ.apply_smul, ← smul_add, add_apply_eq_lieScalar X.2, RingHom.id_apply, smul_eq_mul,
      _root_.map_mul, Algebra.smul_def]

theorem add_apply_eq_lieMultiplier (hS : Function.Injective (algebraMap S B))
    (X : τ.similitudeLieAlgebra) :
    (X : B) + τ X = algebraMap S B (τ.lieMultiplier hS X) :=
  add_apply_eq_lieScalar X.2

theorem lieMultiplier_eq (hS : Function.Injective (algebraMap S B))
    (X : τ.similitudeLieAlgebra) {c : S} (hc : (X : B) + τ X = algebraMap S B c) :
    τ.lieMultiplier hS X = c :=
  similitudeLieAlgebra_scalar_unique hS (τ.add_apply_eq_lieMultiplier hS X) hc

/-- Brackets have multiplier differential `0`. -/
theorem lieMultiplier_lie (hS : Function.Injective (algebraMap S B))
    (X Y : τ.similitudeLieAlgebra) : τ.lieMultiplier hS ⁅X, Y⁆ = 0 := by
  apply lieMultiplier_eq
  rw [_root_.map_zero]
  exact τ.commutator_add_apply (τ.add_apply_eq_lieMultiplier hS X)
    (τ.add_apply_eq_lieMultiplier hS Y)

end Multiplier

end Generic

section Points

variable {R : Type u} {A : Type v} [CommRing R] [Ring A] [Algebra R A]
variable (σ : AlgebraInvolution R A) (S : Type w) [CommRing S] [Algebra R S]

/-- The adjoint action of the similitude group `σ.Points S` on its Lie algebra
`(σ.baseChange S).similitudeLieAlgebra ⊆ S ⊗_R A`. -/
def pointsAdjoint :
    σ.Points S →* Module.End S (σ.baseChange S).similitudeLieAlgebra :=
  (σ.baseChange S).similitudeAdjoint

end Points

end Langlands.Shimura.AlgebraInvolution
