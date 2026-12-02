import Langlands.Shimura.Unitary.SimilitudeLieAlgebra
import Mathlib.Algebra.Lie.Ideal
import Mathlib.Algebra.Lie.Prod

/-! # The unitary Lie algebra and the scalar line -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shimura.AlgebraInvolution

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k B : Type*} [Field k] [Ring B] [Algebra k B]
  (σ : AlgebraInvolution k B) (h : Function.Injective (algebraMap k B))

/-- The multiplier differential as a Lie homomorphism to the scalar Lie algebra. -/
def lieMultiplierHom : σ.similitudeLieAlgebra →ₗ⁅k⁆ k where
  toLinearMap := σ.lieMultiplier h
  map_lie' {x y} := by
    change σ.lieMultiplier h ⁅x, y⁆ = _
    rw [σ.lieMultiplier_lie]
    simp [LieRing.of_associative_ring_bracket, mul_comm]

@[simp] theorem lieMultiplierHom_apply (x : σ.similitudeLieAlgebra) :
    σ.lieMultiplierHom h x = σ.lieMultiplier h x := rfl

/-- The kernel of the multiplier differential consists of the skew elements. -/
theorem mem_lieMultiplierHom_ker_iff (x : σ.similitudeLieAlgebra) :
    x ∈ (σ.lieMultiplierHom h).ker ↔ (x : B) + σ x = 0 := by
  rw [LieHom.mem_ker, lieMultiplierHom_apply, σ.add_apply_eq_lieMultiplier h x,
    ← _root_.map_zero (algebraMap k B), h.eq_iff]

variable [NeZero (2 : k)]

/-- The scalar line splits the multiplier differential by `c ↦ (c/2)·1`. -/
def lieScalarSection : k →ₗ[k] σ.similitudeLieAlgebra where
  toFun c := ⟨algebraMap k B (c / 2), ⟨c, by
    rw [σ.apply_algebraMap, ← _root_.map_add, ← two_mul, mul_comm (2 : k) (c / 2), div_mul_cancel₀ _ (NeZero.ne _)]⟩⟩
  map_add' c d := Subtype.ext (by
    change algebraMap k B ((c + d) / 2) = algebraMap k B (c / 2) + algebraMap k B (d / 2)
    rw [add_div, _root_.map_add])
  map_smul' a c := Subtype.ext (by
    change algebraMap k B ((a * c) / 2) = a • algebraMap k B (c / 2)
    rw [mul_div_assoc, _root_.map_mul, Algebra.smul_def])

@[simp] theorem coe_lieScalarSection (c : k) :
    (σ.lieScalarSection c : B) = algebraMap k B (c / 2) := rfl

@[simp] theorem lieMultiplier_lieScalarSection (c : k) :
    σ.lieMultiplier h (σ.lieScalarSection c) = c := by
  apply σ.lieMultiplier_eq h
  rw [coe_lieScalarSection, σ.apply_algebraMap, ← _root_.map_add, ← two_mul,
    mul_comm (2 : k) (c / 2), div_mul_cancel₀ _ (NeZero.ne _)]

/-- Every element of the scalar line is central in the similitude Lie algebra. -/
@[simp] theorem lieScalarSection_lie (c : k) (x : σ.similitudeLieAlgebra) :
    ⁅σ.lieScalarSection c, x⁆ = 0 := by
  apply Subtype.ext
  change algebraMap k B (c / 2) * (x : B) - (x : B) * algebraMap k B (c / 2) = 0
  rw [Algebra.commutes, sub_self]

@[simp] theorem lie_lieScalarSection (c : k) (x : σ.similitudeLieAlgebra) :
    ⁅x, σ.lieScalarSection c⁆ = 0 := by
  rw [← lie_skew, lieScalarSection_lie, neg_zero]

/-- Subtracting the scalar part projects to the multiplier-one Lie algebra. -/
def unitaryLieProjection : σ.similitudeLieAlgebra →ₗ⁅k⁆ (σ.lieMultiplierHom h).ker where
  toLinearMap := (LinearMap.id - σ.lieScalarSection.comp (σ.lieMultiplier h)).codRestrict
    (σ.lieMultiplierHom h).ker.toSubmodule fun x => by
      change x - σ.lieScalarSection (σ.lieMultiplier h x) ∈ (σ.lieMultiplierHom h).ker
      rw [LieHom.mem_ker, lieMultiplierHom_apply, map_sub, lieMultiplier_lieScalarSection, sub_self]
  map_lie' {x y} := by
    apply Subtype.ext
    change ⁅x, y⁆ - σ.lieScalarSection (σ.lieMultiplier h ⁅x, y⁆) =
      ⁅x - σ.lieScalarSection (σ.lieMultiplier h x), y - σ.lieScalarSection (σ.lieMultiplier h y)⁆
    simp [σ.lieMultiplier_lie, sub_lie, lie_sub]

@[simp] theorem coe_unitaryLieProjection (x : σ.similitudeLieAlgebra) :
    (σ.unitaryLieProjection h x : σ.similitudeLieAlgebra) =
      x - σ.lieScalarSection (σ.lieMultiplier h x) := rfl

/-- The similitude Lie algebra is the direct product of the multiplier-one Lie
algebra and the scalar line. -/
def similitudeLieSplitting : σ.similitudeLieAlgebra ≃ₗ⁅k⁆ (σ.lieMultiplierHom h).ker × k :=
  LieEquiv.ofBijective ((σ.unitaryLieProjection h).prod (σ.lieMultiplierHom h)) (by
    constructor
    · intro x y he
      have hm : σ.lieMultiplier h x = σ.lieMultiplier h y := congrArg Prod.snd he
      have hp : x - σ.lieScalarSection (σ.lieMultiplier h x) =
          y - σ.lieScalarSection (σ.lieMultiplier h y) :=
        congrArg (fun z : (σ.lieMultiplierHom h).ker × k =>
          (z.1 : σ.similitudeLieAlgebra)) he
      rw [hm, sub_left_inj] at hp
      exact hp
    · rintro ⟨x, c⟩
      have hx := (LieHom.mem_ker.mp x.2 : σ.lieMultiplierHom h x.1 = 0)
      change σ.lieMultiplier h x.1 = 0 at hx
      have he : σ.lieMultiplier h (x.1 + σ.lieScalarSection c) = c := by
        rw [map_add, hx, lieMultiplier_lieScalarSection, zero_add]
      refine ⟨x.1 + σ.lieScalarSection c, Prod.ext (Subtype.ext ?_) he⟩
      change x.1 + σ.lieScalarSection c - σ.lieScalarSection
        (σ.lieMultiplier h (x.1 + σ.lieScalarSection c)) = x.1
      rw [he, add_sub_cancel_right])

/-- Subtracting the scalar coordinate preserves commutation with any element of
the ambient algebra. In particular it preserves the Lie algebra of a centralizer. -/
theorem commute_unitaryLieProjection_iff (x : σ.similitudeLieAlgebra) (b : B) :
    Commute (((σ.unitaryLieProjection h x : σ.similitudeLieAlgebra) : B)) b ↔ Commute (x : B) b := by
  change ((x : B) - algebraMap k B (σ.lieMultiplier h x / 2)) * b =
    b * ((x : B) - algebraMap k B (σ.lieMultiplier h x / 2)) ↔ (x : B) * b = b * (x : B)
  rw [sub_mul, mul_sub, Algebra.commutes, sub_left_inj]

end Langlands.Shimura.AlgebraInvolution
