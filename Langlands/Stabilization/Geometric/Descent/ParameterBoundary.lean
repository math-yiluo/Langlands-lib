import Langlands.Stabilization.Geometric.Descent.ParameterLifts
import Langlands.Stabilization.Coefficient.CentreModelTau

/-! # Connecting the group of parameter twists to localization kernels -/

noncomputable section

open CategoryTheory Langlands.Galois Langlands.GaloisCohomology Langlands.ProfiniteCohomology
open scoped Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric.Descent.Parameter

open Elliptic.KerOneFiniteLevel

variable {F : Type} [Field F] [NumberField F]
    {A B : Rep.{0} ℤ Gal(AlgebraicClosure F/F)} [IsSmoothRep A] [IsSmoothRep B] (f : A ⟶ B)

abbrev shaOne (A : Rep.{0} ℤ Gal(AlgebraicClosure F/F)) [IsSmoothRep A] :=
  absoluteSha (PlaceEmbeddings.standard F) A 1

private theorem map_local_zero (z : cocycles A 1) {Kv : Type} [Field Kv] [Algebra F Kv]
    (ι : AlgebraicClosure F →ₐ[F] AlgebraicClosure Kv)
    (h : (localCohomologyMap Kv ι A 1).hom (cohomologyπ A 1 z) = 0) :
    (localCohomologyMap Kv ι B 1).hom (coeffMap f 1 (cohomologyπ A 1 z)) = 0 := by
  rw [localCohomologyMap_eq_map, map_cohomologyπ_eq_zero_iff] at h
  obtain ⟨b, hb⟩ := h
  rw [cohomologyMap_cohomologyπ, localCohomologyMap_eq_map, map_cohomologyπ_eq_zero_iff]
  refine ⟨f.hom b, fun g => ?_⟩
  change val B (push f z) _ = _
  rw [val_push, hb, map_sub, Rep.hom_comm_apply]

theorem map_mem_sha {x : cohomology A 1} (hx : x ∈ shaOne A) : coeffMap f 1 x ∈ shaOne B := by
  obtain ⟨z, rfl⟩ := cohomologyπ_surjective A 1 x
  obtain ⟨hv, hw⟩ := (mem_absoluteSha _ _).mp hx
  exact (mem_absoluteSha _ _).mpr ⟨fun v => map_local_zero f z _ (hv v),
    fun w h => map_local_zero f z _ (hw w h)⟩

theorem shaMap_apply (x : shaOne A) : (Coefficient.shaMap f x).val = coeffMap f 1 x.val := rfl

/-- The comparison of cohomology classes can be made in the localization kernel. -/
theorem lifts_iff_mem_range (a : cocycles B 1) (ha : a ∈ localKernel B) :
    (lifts f a).Nonempty ↔ (⟨cohomologyπ B 1 a, ha⟩ : shaOne B) ∈ (Coefficient.shaMap f).range := by
  rw [nonempty_iff]
  exact ⟨fun ⟨x, hx, he⟩ => ⟨⟨x, hx⟩, Subtype.ext he⟩,
    fun ⟨x, he⟩ => ⟨x.val, x.property, congrArg Subtype.val he⟩⟩

omit [NumberField F] in
theorem push_injective (hf : Function.Injective f.hom) : Function.Injective (push f) := by
  intro z w he
  apply Elliptic.KerOneFiniteLevel.cocycles_ext
  intro g
  apply hf
  rw [← val_push, ← val_push, he]

/-- Representatives of a twist and of its connecting class, related by
an equality of cocycles in the larger centre. -/
def Relates (k : twists f) (x : shaOne A) : Prop :=
  ∃ (b : B) (z : cocycles A 1), quotient f b = k.val ∧ cohomologyπ A 1 z = x.val ∧
    push f z = boundary B b

theorem exists_related (k : twists f) : ∃ x, Relates f k x := by
  obtain ⟨b, hb, he⟩ := k.property
  obtain ⟨z, hz, h⟩ := hb
  exact ⟨⟨_, hz⟩, b, z, he, rfl, h⟩

variable (hf : Function.Injective f.hom)

include hf in
theorem related_unique {k : twists f} {x y : shaOne A}
    (h : Relates f k x) (h' : Relates f k y) : x = y := by
  obtain ⟨b, z, hb, hz, he⟩ := h
  obtain ⟨c, w, hc, hw, he'⟩ := h'
  obtain ⟨d, hd⟩ := QuotientAddGroup.eq_iff_sub_mem.mp (hb.trans hc.symm)
  change f.hom d = b - c at hd
  have hm : boundary A d = z - w := by
    apply push_injective f hf
    rw [push_boundary, hd, map_sub, map_sub, he, he']
  apply Subtype.ext
  rw [← hz, ← hw, ← sub_eq_zero, ← map_sub, class_zero]
  exact ⟨d, hm⟩

theorem related_add {k l : twists f} {x y : shaOne A}
    (h : Relates f k x) (h' : Relates f l y) : Relates f (k + l) (x + y) := by
  obtain ⟨b, z, hb, hz, he⟩ := h
  obtain ⟨c, w, hc, hw, he'⟩ := h'
  exact ⟨b + c, z + w, by rw [map_add, hb, hc]; rfl, by rw [map_add, hz, hw]; rfl,
    by rw [map_add, map_add, he, he']⟩

/-- The connecting homomorphism on twists, with values in the ambient
localization kernel. -/
def connecting (hf : Function.Injective f.hom) : twists f →+ shaOne A where
  toFun k := (exists_related f k).choose
  map_zero' := related_unique f hf (exists_related f _).choose_spec
    ⟨0, 0, map_zero _, map_zero _, by rw [map_zero, map_zero]⟩
  map_add' k l := related_unique f hf (exists_related f _).choose_spec
    (related_add f (exists_related f k).choose_spec (exists_related f l).choose_spec)

theorem connects (k : twists f) : Relates f k (connecting f hf k) :=
  (exists_related f k).choose_spec

/-- Exactness at the ambient localization kernel. -/
theorem range_connecting : (connecting f hf).range = (Coefficient.shaMap f).ker := by
  ext x
  constructor
  · rintro ⟨k, rfl⟩
    obtain ⟨b, z, _, hz, he⟩ := connects f hf k
    apply Subtype.ext
    change coeffMap f 1 (connecting f hf k).val = 0
    rw [← hz, cohomologyMap_cohomologyπ, class_zero]
    exact ⟨b, he.symm⟩
  · intro hx
    obtain ⟨z, hz⟩ := cohomologyπ_surjective A 1 x.val
    have h : coeffMap f 1 x.val = 0 := congrArg Subtype.val ((Coefficient.shaMap f).mem_ker.mp hx)
    rw [← hz, cohomologyMap_cohomologyπ, class_zero] at h
    obtain ⟨b, hb⟩ := h
    have hloc : z ∈ localKernel A := by
      change cohomologyπ A 1 z ∈ shaOne A
      rw [hz]
      exact x.property
    have hk := (mem_twists f b).mpr ⟨z, hloc, hb.symm⟩
    exact ⟨⟨_, hk⟩, related_unique f hf (connects f hf _) ⟨b, z, rfl, hz, hb.symm⟩⟩

/-- Project a fixed element of the larger centre to the twist group. -/
def fixedMap : (boundary B).ker →+ twists f :=
  ((quotient f).comp (boundary B).ker.subtype).codRestrict (twists f) fun b => by
    apply (mem_twists f b.val).mpr
    rw [(boundary B).mem_ker.mp b.property]
    exact (induced f).zero_mem

/-- The coefficient homomorphism restricted to fixed points. -/
def fixedInclusion : (boundary A).ker →+ (boundary B).ker :=
  (f.hom.toAddMonoidHom.comp (boundary A).ker.subtype).codRestrict (boundary B).ker fun a => by
    change boundary B (f.hom a.val) = 0
    rw [← push_boundary, (boundary A).mem_ker.mp a.property, map_zero]

omit [NumberField F] in
include hf in
theorem fixedInclusion_injective : Function.Injective (fixedInclusion f) :=
  fun _ _ h => Subtype.ext (hf (congrArg Subtype.val h))

include hf in
theorem ker_fixedMap : (fixedMap f).ker = (fixedInclusion f).range := by
  ext b
  constructor
  · intro hb
    have hq : quotient f b.val = 0 := congrArg Subtype.val ((fixedMap f).mem_ker.mp hb)
    obtain ⟨a, ha⟩ := (QuotientAddGroup.eq_zero_iff _).mp hq
    change f.hom a = b.val at ha
    have hm : boundary A a = 0 := by
      apply push_injective f hf
      rw [push_boundary, ha, (boundary B).mem_ker.mp b.property, map_zero]
    exact ⟨⟨a, hm⟩, Subtype.ext ha⟩
  · rintro ⟨a, rfl⟩
    apply Subtype.ext
    change quotient f (f.hom a.val) = 0
    exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨a.val, rfl⟩

/-- Exactness at the twist group. -/
theorem ker_connecting : (connecting f hf).ker = (fixedMap f).range := by
  ext k
  constructor
  · intro hk
    obtain ⟨b, z, hb, hz, he⟩ := connects f hf k
    rw [(connecting f hf).mem_ker.mp hk] at hz
    obtain ⟨d, hd⟩ := (class_zero A z).mp hz
    have hfix : boundary B (b - f.hom d) = 0 := by
      rw [map_sub, ← push_boundary, hd, he, sub_self]
    have hq : quotient f (f.hom d) = 0 := QuotientAddGroup.eq_zero_iff _ |>.mpr ⟨d, rfl⟩
    refine ⟨⟨_, hfix⟩, Subtype.ext ?_⟩
    change quotient f (b - f.hom d) = k.val
    rw [map_sub, hq, sub_zero, hb]
  · rintro ⟨b, rfl⟩
    apply related_unique f hf (connects f hf _)
    exact ⟨b.val, 0, rfl, map_zero _, (map_zero _).trans ((boundary B).mem_ker.mp b.property).symm⟩

end Langlands.Stabilization.Geometric.Descent.Parameter
