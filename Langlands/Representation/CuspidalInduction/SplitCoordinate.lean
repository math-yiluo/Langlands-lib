import Langlands.Representation.CuspidalInduction.SectionImage

/-! Project the full inverse image onto the central kernel along
the chosen splitting. This coordinate is independent of the point
of definition, even when computed after conjugation. -/
noncomputable section
namespace CuspidalInduction.Cover.SectionAt
open Langlands
variable {G E T : Type*} [Group G] [Group E] [TopologicalSpace G] [TopologicalSpace E]
    {q : E →* G} {K : T → Subgroup G} (j : SectionAt q K)

def down (q : E →* G) (B : Subgroup G) : B.comap q →* B :=
  (q.comp (B.comap q).subtype).codRestrict B fun a => a.property

def coordinate (x : T) (e : (K x).comap q) : q.ker :=
  ⟨e.val * (j.lift x (down q (K x) e))⁻¹,by
    rw [MonoidHom.mem_ker,map_mul,map_inv,j.proj]
    exact mul_inv_cancel _⟩

theorem recover (x : T) (e : (K x).comap q) :
    (j.coordinate x e).val * j.lift x (down q (K x) e) = e.val :=
  inv_mul_cancel_right _ _

theorem coordinate_eq {x : T} (e : (K x).comap q) (z : q.ker) (a : K x)
    (eq : e.val = z.val * j.lift x a) : j.coordinate x e = z := by
  have h : down q (K x) e = a := by
    apply Subtype.ext
    change q e.val = a.val
    rw [eq,map_mul,MonoidHom.mem_ker.mp z.property,j.proj,one_mul]
  apply Subtype.ext
  change e.val * (j.lift x (down q (K x) e))⁻¹ = z.val
  rw [h,eq,mul_inv_cancel_right]

theorem coordinate_one {x : T} (e : (K x).comap q) :
    j.coordinate x e = 1 ↔ e.val ∈ (j.lift x).range := by
  constructor
  · intro he
    have eq := j.recover x e
    rw [he,Subgroup.coe_one,one_mul] at eq
    exact ⟨_,eq⟩
  rintro ⟨a,ha⟩
  exact j.coordinate_eq e 1 a (by rw [Subgroup.coe_one,one_mul,ha])

variable (ext : Extension q)

include ext in
theorem coordinate_mul (x : T) (a b : (K x).comap q) :
    j.coordinate x (a * b) = j.coordinate x a * j.coordinate x b := by
  apply j.coordinate_eq _ _ (down q (K x) a * down q (K x) b)
  have comm := Subgroup.mem_center_iff.mp (ext.central (j.coordinate x b).property)
    (j.lift x (down q (K x) a))
  rw [Subgroup.coe_mul,Subgroup.coe_mul,map_mul,
    mul_assoc (j.coordinate x a).val,← mul_assoc (j.coordinate x b).val,← comm,
    mul_assoc (j.lift x _),j.recover,← mul_assoc,j.recover]

def kernelCoordinate (ext : Extension q) (x : T) : (K x).comap q →* q.ker where
  toFun := j.coordinate x
  map_one' := j.coordinate_eq _ _ 1 (by simp)
  map_mul' := j.coordinate_mul ext x

include ext in
theorem coordinate_conjugate {x y : T} (a : (K x).comap q) (b : (K y).comap q)
    (u : E) (eq : b.val = u * a.val * u⁻¹) : j.coordinate y b = j.coordinate x a := by
  have hb : (down q (K y) b).val = q u * (down q (K x) a).val * (q u)⁻¹ := by
    change q b.val = q u * q a.val * (q u)⁻¹
    rw [eq,map_mul,map_mul,map_inv]
  apply j.coordinate_eq _ _ (down q (K y) b)
  rw [j.equiv u x y _ _ hb,← mul_assoc,← mul_assoc,
    ← Subgroup.mem_center_iff.mp (ext.central (j.coordinate x a).property) u,
    mul_assoc u _ (j.lift _ _),j.recover,eq]

include ext in
theorem continuous_coordinate [IsTopologicalGroup E] (x : T) :
    Continuous (j.kernelCoordinate ext x) := by
  have h : Continuous (down q (K x)) :=
    (ext.cont.comp continuous_subtype_val).subtype_mk _
  exact (continuous_subtype_val.mul ((j.cont x).comp h).inv).subtype_mk _

end CuspidalInduction.Cover.SectionAt
