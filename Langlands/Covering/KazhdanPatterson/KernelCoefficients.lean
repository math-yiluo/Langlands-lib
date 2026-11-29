import Langlands.Covering.BrylinskiDeligne.SymplecticSteinbergK2
import Langlands.Covering.KazhdanPatterson.SteinbergPushout
import Langlands.KTheory.MilnorK2

/-! # The Hilbert coefficient maps on the two type A kernel presentations -/

namespace Langlands.KazhdanPatterson

open Covering.BrylinskiDeligne
open KTheory (MilnorK2 SteinbergSymbol)

universe u

variable {F A : Type u} [Field F] [CommGroup A]
  (H : Fˣ →* Fˣ →* A) (hH : ∀ a b : Fˣ, (a : F) + (b : F) = 1 → H a b = 1)

/-- The inverse of the Hilbert pairing as a symbol for the Milnor kernel. -/
def inverseMilnorSymbol : SteinbergSymbol F A where
  toFun a b := H⁻¹ a b
  map_mul_left' a b d := by rw [map_mul, MonoidHom.mul_apply]
  map_mul_right' a b d := (H⁻¹ a).map_mul b d
  steinberg' a b hab := by simp [hH a b hab]

/-- The inverse of the Hilbert pairing as a Steinberg cocycle for the symplectic kernel. -/
def inverseSymplecticSymbol : SteinbergCocycle F A where
  toFun a b := H⁻¹ a b
  cocycle a b d := by
    simp only [map_mul, MonoidHom.mul_apply]
    rw [mul_assoc]
  one_one := by simp
  inv_inv a b := by simp [MonoidHom.inv_apply]
  one_sub_mul a b ha := by
    have h : (a : F) + (oneSubUnit a ha : F) = 1 := by
      rw [coe_oneSubUnit, add_comm, sub_add_cancel]
    change H⁻¹ a b = (H⁻¹ a) (oneSubUnit a ha * b)
    rw [map_mul]
    simp [hH a _ h]

variable {r : ℕ}

/-- The inverse Hilbert map on the type A kernel in rank at least two, via the
kernel identification with Milnor `K₂`. -/
def milnorKernelCoefficient
    (k : MilnorK2 F ≃* (typeASteinbergProjection (r + 2) F).ker) :
    (typeASteinbergProjection (r + 2) F).ker →* A :=
  (MilnorK2.lift (inverseMilnorSymbol H hH)).comp k.symm.toMonoidHom

theorem milnorKernelCoefficient_simpleDefect
    (k : MilnorK2 F ≃* (typeASteinbergProjection (r + 2) F).ker)
    (hk : ∀ (i : Fin (r + 2)) (a b : Fˣ),
      k (MilnorK2.symbol F a b) = typeASteinbergDefect (TypeARoot.simple i) a b)
    (i : Fin (r + 2)) (a b : Fˣ) :
    milnorKernelCoefficient H hH k (typeASteinbergDefect (TypeARoot.simple i) a b) = H⁻¹ a b := by
  rw [← hk, milnorKernelCoefficient, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    MulEquiv.symm_apply_apply, MilnorK2.lift_symbol]
  rfl

/-- The inverse Hilbert map on the rank-one kernel, via the symplectic Steinberg presentation. -/
def symplecticKernelCoefficient
    (k : SymplecticSteinbergK2 F ≃* (typeASteinbergProjection 1 F).ker) :
    (typeASteinbergProjection 1 F).ker →* A :=
  (SymplecticSteinbergK2.lift (inverseSymplecticSymbol H hH)).comp k.symm.toMonoidHom

theorem symplecticKernelCoefficient_simpleDefect
    (k : SymplecticSteinbergK2 F ≃* (typeASteinbergProjection 1 F).ker)
    (hk : ∀ (i : Fin 1) (a b : Fˣ),
      k (SymplecticSteinbergK2.symbol a b) = typeASteinbergDefect (TypeARoot.simple i) a b)
    (i : Fin 1) (a b : Fˣ) :
    symplecticKernelCoefficient H hH k (typeASteinbergDefect (TypeARoot.simple i) a b) = H⁻¹ a b := by
  rw [← hk, symplecticKernelCoefficient, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    MulEquiv.symm_apply_apply, SymplecticSteinbergK2.lift_symbol]
  rfl

end Langlands.KazhdanPatterson
