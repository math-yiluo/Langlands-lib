import Langlands.Representation.CuspidalInduction.CoverCore
import Mathlib.Topology.Maps.Proper.Basic

/-! Properness of the finite central quotient.
Lifts of central elements have central kernel-order powers. -/
noncomputable section
namespace CuspidalInduction.Cover
open Langlands Filter Topology
open scoped NNReal
variable {G E T : Type*} [Group G] [TopologicalSpace G] [Group E] [TopologicalSpace E]
    {q : E →* G}

variable (ext : Extension q)
include ext

theorem finite_fiber (g : G) : (q ⁻¹' {g} : Set E).Finite := by
  obtain ⟨a,rfl⟩ := ext.onto g
  apply (ext.finite.image (fun z => z * a)).subset
  intro e he
  change q e = q a at he
  exact ⟨e*a⁻¹,by
    change q (e*a⁻¹) = 1
    rw [map_mul,map_inv,he,mul_inv_cancel],inv_mul_cancel_right _ _⟩

theorem central_power {a : E} (ha : q a ∈ Subgroup.center G) :
    a ^ Nat.card q.ker ∈ Subgroup.center E := by
  let _ : Finite q.ker := ext.finite
  apply Subgroup.mem_center_iff.mpr
  intro e
  let z : q.ker := ⟨e*a*e⁻¹*a⁻¹,by
    rw [MonoidHom.mem_ker,map_mul,map_mul,map_mul,map_inv,map_inv,
      Subgroup.mem_center_iff.mp ha (q e),mul_inv_cancel_right,mul_inv_cancel]⟩
  have comm : Commute z.val a := (Subgroup.mem_center_iff.mp (ext.central z.property) a).symm
  have pow : z.val ^ Nat.card q.ker = 1 :=
    congrArg Subtype.val (show z ^ Nat.card q.ker = 1 from pow_card_eq_one')
  have he : (MulAut.conj e) a = z.val * a := by
    change e*a*e⁻¹ = e*a*e⁻¹*a⁻¹*a
    rw [inv_mul_cancel_right]
  have hp : (MulAut.conj e) (a ^ Nat.card q.ker) = a ^ Nat.card q.ker := by
    rw [map_pow,he,comm.mul_pow,pow,one_mul]
  exact mul_inv_eq_iff_eq_mul.mp hp

theorem proper [IsTopologicalGroup E] : IsProperMap q := by
  let _ : Finite q.ker := ext.finite
  refine isProperMap_iff_isClosedMap_and_compact_fibers.mpr
    ⟨ext.cont,?_,fun g => (finite_fiber ext g).isCompact⟩
  intro S hs
  apply (ext.opened.isQuotientMap ext.cont ext.onto).isClosed_preimage.mp
  have e : q ⁻¹' (q '' S) = ⋃ z : q.ker, (fun x => x * z.val) ⁻¹' S := by
    ext x
    constructor
    · rintro ⟨y,hy,h⟩
      let z : q.ker := ⟨x⁻¹*y,by rw [MonoidHom.mem_ker,map_mul,map_inv,h,inv_mul_cancel]⟩
      exact Set.mem_iUnion.mpr ⟨z, show x * (x⁻¹*y) ∈ S from by rwa [mul_inv_cancel_left]⟩
    intro hx
    obtain ⟨z,hz⟩ := Set.mem_iUnion.mp hx
    exact ⟨x*z.val,hz,by rw [map_mul,MonoidHom.mem_ker.mp z.property,mul_one]⟩
  rw [e]
  exact isClosed_iUnion_of_finite fun _ => hs.preimage (continuous_id.mul continuous_const)

omit ext in
theorem project_center (onto : Function.Surjective q) {e : E} (he : e ∈ Subgroup.center E) :
    q e ∈ Subgroup.center G := by
  apply Subgroup.mem_center_iff.mpr
  intro a
  obtain ⟨b,rfl⟩ := onto a
  exact (map_mul q b e).symm.trans
    ((congrArg q (Subgroup.mem_center_iff.mp he b)).trans (map_mul q e b))

end CuspidalInduction.Cover
