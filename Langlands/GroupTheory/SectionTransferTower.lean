import Langlands.GroupTheory.SectionTransfer

/-! # The kernel factors of a composite section -/

noncomputable section

namespace Langlands.GroupExtensionPushout.Section

universe u v w z

variable {W : Type u} {G : Type v} {H : Type w} [Group W] [Group G] [Group H]
    (q : W →* H) (p : H →* G)

/-- The inner quotient of a two-stage extension. -/
def innerQuotient : (p.comp q).ker →* p.ker where
  toFun x := ⟨q x.val, x.property⟩
  map_one' := Subtype.ext q.map_one
  map_mul' _ _ := Subtype.ext (q.map_mul _ _)

theorem innerQuotient_surjective (hq : Function.Surjective q) :
    Function.Surjective (innerQuotient q p) := by
  rintro ⟨h, hh⟩
  obtain ⟨x, rfl⟩ := hq h
  exact ⟨⟨x, hh⟩, rfl⟩

/-- The inner kernel as a subgroup of the original group. -/
def innerKernel : (innerQuotient q p).ker →* q.ker where
  toFun x := ⟨x.val.val, congrArg Subtype.val (MonoidHom.mem_ker.mp x.property)⟩
  map_one' := rfl
  map_mul' _ _ := rfl

variable (s : Section (p.comp q))

/-- Coordinates of the intermediate group given by the outer section. -/
def quotientCoordinates : G × p.ker ≃ H where
  toFun a := a.2.val * q (s a.1)
  invFun h := (p h, ⟨h * (q (s (p h)))⁻¹, by
    rw [MonoidHom.mem_ker, map_mul, map_inv, ← MonoidHom.comp_apply, s.map_apply,
      mul_inv_cancel]⟩)
  left_inv := by
    rintro ⟨g, h⟩
    have hp : p (h.val * q (s g)) = g := by
      rw [map_mul, MonoidHom.mem_ker.mp h.property, one_mul]
      exact s.map_apply g
    apply Prod.ext
    · exact hp
    · apply Subtype.ext
      change h.val * q (s g) * (q (s (p (h.val * q (s g)))))⁻¹ = h.val
      rw [hp, mul_inv_cancel_right]
  right_inv h := inv_mul_cancel_right h _

@[simp] theorem quotientCoordinates_apply (g : G) (h : p.ker) :
    quotientCoordinates q p s (g,h) = h.val * q (s g) := rfl

@[simp] theorem projection_quotientCoordinates (g : G) (h : p.ker) :
    p (quotientCoordinates q p s (g,h)) = g := by
  rw [quotientCoordinates_apply, map_mul, MonoidHom.mem_ker.mp h.property, one_mul]
  exact s.map_apply g

variable (t : Section (innerQuotient q p))

/-- First lift through the outer quotient, then correct by the inner section. -/
def composite : Section q where
  toFun h := (t ((quotientCoordinates q p s).symm h).2).val * s (p h)
  right_inv h := by
    obtain ⟨⟨g,h⟩, rfl⟩ := (quotientCoordinates q p s).surjective h
    rw [map_mul, Equiv.symm_apply_apply, projection_quotientCoordinates]
    exact congrArg (fun u : p.ker => u.val * q (s g)) (t.map_apply h)
  normalized := by
    have h : (quotientCoordinates q p s).symm 1 = (1,1) := by
      apply (quotientCoordinates q p s).injective
      simp
    simp [h]

@[simp] theorem composite_apply (g : G) (h : p.ker) :
    composite q p s t (quotientCoordinates q p s (g,h)) = (t h).val * s g := by
  change (t ((quotientCoordinates q p s).symm _).2).val * s (p _) = _
  rw [Equiv.symm_apply_apply, projection_quotientCoordinates]

lemma quotientCoordinates_translate (g : G) (h : p.ker) (x : W) :
    quotientCoordinates q p s (g,h) * q x =
      quotientCoordinates q p s (g * (p.comp q) x, h * innerQuotient q p (s.factor g x)) := by
  change h.val * q (s g) * q x =
    h.val * q (s g * x * (s (g * (p.comp q) x))⁻¹) * q (s (g * (p.comp q) x))
  rw [map_mul, map_mul, map_inv]
  group

/-- The two coordinate changes in the kernel are exactly successive section factors. -/
theorem composite_factor (g : G) (h : p.ker) (x : W) :
    (composite q p s t).factor (quotientCoordinates q p s (g,h)) x =
      innerKernel q p (t.factor h (s.factor g x)) := by
  apply Subtype.ext
  rw [factor_val, quotientCoordinates_translate, composite_apply, composite_apply]
  change (t h).val * s g * x *
      ((t (h * innerQuotient q p (s.factor g x))).val * s (g * (p.comp q) x))⁻¹ =
    (t h).val * (s g * x * (s (g * (p.comp q) x))⁻¹) *
      (t (h * innerQuotient q p (s.factor g x))).val⁻¹
  group

/-- When the weights depend only on the outer quotient, the weighted product
for the composite section is the product of the inner transfers. -/
theorem prod_composite_factor [Fintype H] [Fintype G] [Fintype p.ker]
    {A : Type z} [CommGroup A] (f : G → q.ker →* A) (x : W) :
    (∏ h : H, f (p h) ((composite q p s t).factor h x)) =
      ∏ g : G, MonoidHom.transfer ((f g).comp (innerKernel q p)) (s.factor g x) := by
  rw [← Equiv.prod_comp (quotientCoordinates q p s)
    (fun h => f (p h) ((composite q p s t).factor h x)), Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun g _ => ?_
  rw [transfer_factor t]
  refine Finset.prod_congr rfl fun h _ => ?_
  rw [projection_quotientCoordinates, composite_factor, MonoidHom.comp_apply]

end Langlands.GroupExtensionPushout.Section
