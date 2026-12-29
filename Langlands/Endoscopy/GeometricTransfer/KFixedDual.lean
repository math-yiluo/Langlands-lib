import Langlands.Endoscopy.GeometricTransfer.KFiberCharacters
import Langlands.Endoscopy.GeometricTransfer.KContraction
import Langlands.Endoscopy.GeometricTransfer.KEnclosingWeil

/-! # The torus of twist-fixed cocharacters in the dual torus -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer.RealPhase
open SimultaneousTransfer
local notation "Γ" => GaloisSide ℝ
variable {A B M : Type} [CommGroup A] [MulDistribMulAction Γ A]
  [CommGroup B] [CommGroup M] {D : Coordinates conjugation A B} {P : Presentation D M}

theorem form_lattice (M : Type) [CommGroup M] [Module.Free ℤ (Additive M)]
    [Module.Finite ℤ (Additive M)] :
    Module.Free ℤ (Additive (ZForm M)) ∧ Module.Finite ℤ (Additive (ZForm M)) := by
  let i : Additive (ZForm M) →+ (Contraction.Index M → ℤ) := AddMonoidHom.mk'
    (fun q j => (q.toMul (Contraction.vector M j)).toAdd) (fun _ _ => rfl)
  have hi : Function.Injective i.toIntLinearMap := by
    intro q r h
    apply Additive.toMul.injective
    rw [← Contraction.expand_form q.toMul, ← Contraction.expand_form r.toMul]
    exact Finset.prod_congr rfl fun j _ => congrArg (fun n : ℤ => Contraction.coord M j ^ n)
      (congrFun (show i q = i r from h) j)
  let e := LinearEquiv.ofInjective _ hi
  exact ⟨Module.Free.of_equiv e.symm, Module.Finite.equiv e.symm⟩

namespace Presentation.Difference
variable (X : P.Difference)

/-- The cocharacter involution restricted to the kernel of the difference. -/
def fixedAction : Characters X.q.ker where
  τ := (P.source.τ.comp X.q.ker.subtype).codRestrict X.q.ker (by
    intro m
    change X.q (P.source.τ m.val) = 1
    rw [X.equivariant, show X.q m.val = 1 from m.property, map_one])
  involutive m := Subtype.ext (P.source.involutive m.val)

/-- Character group of the correcting torus with its involution. -/
def fixedForms : Characters (ZForm X.q.ker) where
  τ := MonoidHom.mk' (fun q => q.comp X.fixedAction.τ) (fun _ _ => rfl)
  involutive q := MonoidHom.ext fun m => congrArg q (X.fixedAction.involutive m)

theorem fixed_equivariant (x : ComplexDual X.q.ker) :
    dualMap X.q.ker.subtype (x.comp X.fixedForms.τ) =
      dualMap P.source.τ (dualMap X.q.ker.subtype x) := rfl

theorem fixed_iff (θ : M →* M) (ha : ∀ m, (X.q m).val = m / θ m) (m : M) :
    m ∈ X.q.ker ↔ θ m = m := by
  rw [MonoidHom.mem_ker, Subtype.ext_iff, ha, Subgroup.coe_one, div_eq_one, eq_comm]

theorem fixed_image (θ : M →* M) (ha : ∀ m, (X.q m).val = m / θ m)
    (x : ComplexDual X.q.ker) :
    dualMap θ (dualMap X.q.ker.subtype x) = dualMap X.q.ker.subtype x := by
  apply MonoidHom.ext; intro q
  exact congrArg x (MonoidHom.ext fun m => congrArg q ((X.fixed_iff θ ha m.val).mp m.property))

variable [Module.Free ℤ (Additive M)] [Module.Finite ℤ (Additive M)]

theorem fixed_lattice : Module.Free ℤ (Additive (ZForm X.q.ker)) ∧
    Module.Finite ℤ (Additive (ZForm X.q.ker)) := by
  obtain ⟨hf, hn⟩ := subgroup_lattice X.q.ker ⟨inferInstance, inferInstance⟩
  exact form_lattice X.q.ker

private theorem retraction : ∃ (l : P.r.ker →* M) (p : M →* X.q.ker),
    (∀ m, (p m).val * l (X.q m) = m) ∧ ∀ m : X.q.ker, p m.val = m := by
  obtain ⟨hf, -⟩ := subgroup_lattice P.r.ker ⟨inferInstance, inferInstance⟩
  obtain ⟨l, hl⟩ := X.exists_splitting
  let p : M →* X.q.ker := (MonoidHom.id M / l.comp X.q).codRestrict X.q.ker (by
    intro m
    change X.q (m / l (X.q m)) = 1
    rw [map_div, hl, div_eq_one])
  refine ⟨l, p, fun m => div_mul_cancel m _, ?_⟩
  intro m
  apply Subtype.ext
  change m.val / l (X.q m.val) = m.val
  rw [show X.q m.val = 1 from m.property, map_one, div_one]

theorem fixed_injective : Function.Injective (dualMap X.q.ker.subtype) := by
  obtain ⟨_, p, -, hp⟩ := X.retraction
  intro x y h
  apply MonoidHom.ext; intro q
  have e : (q.comp p).comp X.q.ker.subtype = q := MonoidHom.ext fun m => congrArg q (hp m)
  simpa only [dualMap_apply, e] using DFunLike.congr_fun h (q.comp p)

/-- Exactness at the presenting dual torus. The kernel uses the surjection to
relations before composing with their inclusion in the presenting lattice. -/
theorem fixed_range (x : ComplexDual M) :
    x ∈ (dualMap X.q.ker.subtype).range ↔ dualMap X.q x = 1 := by
  constructor
  · rintro ⟨y, rfl⟩
    apply MonoidHom.ext; intro q
    have h : (q.comp X.q).comp X.q.ker.subtype = 1 := by
      apply MonoidHom.ext; intro m
      change q (X.q m.val) = 1
      rw [show X.q m.val = 1 from m.property, map_one]
    rw [dualMap_apply, dualMap_apply, h, map_one]; rfl
  intro hx
  obtain ⟨l, p, hp, -⟩ := X.retraction
  refine ⟨dualMap p x, ?_⟩
  apply MonoidHom.ext; intro q
  have he : (q.comp X.q.ker.subtype).comp p * (q.comp l).comp X.q = q := by
    apply MonoidHom.ext; intro m
    change q (p m).val * q (l (X.q m)) = q m
    rw [← map_mul, hp]
  have h := congrArg x he
  rw [map_mul, ← dualMap_apply X.q, hx, MonoidHom.one_apply, mul_one] at h
  exact h

end Presentation.Difference
end Langlands.Endoscopy.GeometricTransfer.RealPhase
