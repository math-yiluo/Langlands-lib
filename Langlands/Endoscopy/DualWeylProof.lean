import Langlands.Endoscopy.DualRootDatum

/-! # The Weyl group of the dual root datum -/

noncomputable section

namespace Langlands.Endoscopy

variable {I X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (P : RootDatum I X Y)

/-- Duality carries a root reflection to the reflection in the corresponding coroot. -/
theorem flipAut_reflection (i : I) :
    flipAut P (RootPairing.Equiv.reflection P i) = RootPairing.Equiv.reflection P.flip i := by
  apply RootPairing.Equiv.weightHom_injective P.flip
  ext y
  rw [RootPairing.Equiv.weightHom_apply, flipAut_weight,
    RootPairing.Equiv.reflection_coweightEquiv, RootPairing.Equiv.weightHom_apply,
    RootPairing.Equiv.reflection_weightEquiv]
  rfl

/-- The generators on the dual side are precisely the images of the original generators. -/
theorem map_weylGroup_flipAut :
    P.weylGroup.map (flipAut P).toMonoidHom = P.flip.weylGroup := by
  rw [RootPairing.weylGroup, MonoidHom.map_closure, ← Set.range_comp,
    RootPairing.weylGroup]
  exact congrArg (fun f => Subgroup.closure (Set.range f)) (funext (flipAut_reflection P))

theorem mem_weylGroup_iff_flipAut (a : P.Aut) :
    a ∈ P.weylGroup ↔ flipAut P a ∈ P.flip.weylGroup := by
  rw [← map_weylGroup_flipAut, Subgroup.mem_map_equiv, MulEquiv.symm_apply_apply]

/-- The restriction of duality to the Weyl groups. -/
def flipWeyl : P.weylGroup ≃* P.flip.weylGroup :=
  ((flipAut P).subgroupMap P.weylGroup).trans (MulEquiv.subgroupCongr (map_weylGroup_flipAut P))

theorem flipWeyl_val (w : P.weylGroup) : (flipWeyl P w).val = flipAut P w.val := rfl

theorem flipWeyl_weight (w : P.weylGroup) (y : Y) :
    (flipWeyl P w).val.weightEquiv y = w.val.coweightEquiv.symm y :=
  flipAut_weight P w.val y

theorem flipWeyl_coweight (w : P.weylGroup) (x : X) :
    (flipWeyl P w).val.coweightEquiv x = w.val.weightEquiv.symm x :=
  flipAut_coweight P w.val x

/-- A based automorphism normalizes the Weyl group by permuting its generating reflections. -/
theorem basedAutomorphisms_le_normalizer_weylGroup (b : P.Base) :
    basedAutomorphisms P b ≤ Subgroup.normalizer P.weylGroup := by
  rw [RootPairing.weylGroup, Subgroup.le_normalizer_closure_iff]
  rintro a _ _ ⟨i, rfl⟩
  have h : a * RootPairing.Equiv.reflection P i * a⁻¹ =
      RootPairing.Equiv.reflection P (a.indexEquiv i) := by
    apply mul_inv_eq_iff_eq_mul.mpr
    apply RootPairing.Equiv.weightHom_injective P
    ext x
    exact a.weightEquiv_reflection i x
  rw [h]
  exact P.reflection_mem_weylGroup _

/-- Duality identifies the Weyl groups equivariantly for the based automorphisms. -/
theorem dualWeyl : DualWeylStatement := by
  intro I X Y _ _ P b
  refine ⟨flipAut_reflection P, mem_weylGroup_iff_flipAut P, flipWeyl P,
    flipWeyl_val P, flipWeyl_weight P, ?_⟩
  intro a w
  have ha := basedAutomorphisms_le_normalizer_weylGroup P b a.property
  have hw := (Subgroup.mem_normalizer_iff.mp ha w.val).mp w.property
  refine ⟨⟨_, hw⟩, rfl, ?_⟩
  change flipAut P (a.val * w.val * a.val⁻¹) =
    flipAut P a.val * flipAut P w.val * (flipAut P a.val)⁻¹
  rw [map_mul, map_mul, map_inv]

end Langlands.Endoscopy
