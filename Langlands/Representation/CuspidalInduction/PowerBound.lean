import Mathlib.GroupTheory.FiniteAbelian.Basic
import Langlands.Representation.CuspidalInduction.CoverAlmostFG
import Langlands.Representation.CuspidalInduction.CompactModulo

/-! Compactness modulo the center ascends through the cover. The discrete
central quotient may have torsion. No coefficient inverses are used here. -/
noncomputable section
namespace CuspidalInduction.Cover
open Langlands.ZCompact
open scoped Pointwise

theorem power_cosets {A : Type*} [CommGroup A] [Group.FG A] {n : ℕ} (hn : 0 < n) :
    ∃ T : Set A, T.Finite ∧ ∀ z : A, ∃ a ∈ T, ∃ b : A, a * b^n = z := by
  let H := (powMonoidHom (α := A) n).range
  have : Finite (A ⧸ H) := by
    apply CommGroup.finite_of_fg_isMulTorsion
    intro z
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective H z
    apply isOfFinOrder_iff_pow_eq_one.mpr
    refine ⟨n,hn,?_⟩
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr ⟨x,rfl⟩
  choose s hs using QuotientGroup.mk'_surjective H
  refine ⟨Set.range s,Set.finite_range s,fun z => ?_⟩
  let a := s (QuotientGroup.mk' H z)
  have mem : a⁻¹ * z ∈ H := QuotientGroup.eq.mp (hs (QuotientGroup.mk' H z))
  obtain ⟨b,hb⟩ := mem
  change b^n = a⁻¹ * z at hb
  exact ⟨a,⟨_,rfl⟩,b,by rw [hb,mul_inv_cancel_left]⟩

theorem compact_power_cosets {A : Type*} [CommGroup A] [TopologicalSpace A]
    [IsTopologicalGroup A] (fg : AlmostFG A) {n : ℕ} (hn : 0 < n) :
    ∃ C : Set A, IsCompact C ∧ ∀ z : A, ∃ a ∈ C, ∃ b : A, a * b^n = z := by
  obtain ⟨K,cp,hnorm,hfg⟩ := fg
  let p := QuotientGroup.mk' K.toSubgroup
  choose s hs using QuotientGroup.mk'_surjective K.toSubgroup
  obtain ⟨T,fin,hT⟩ := power_cosets (A := A ⧸ K.toSubgroup) hn
  refine ⟨(s '' T) * (K : Set A),(fin.image s).isCompact.mul cp,fun z => ?_⟩
  obtain ⟨a,ha,b,hb⟩ := hT (p z)
  have sub : (s a)⁻¹ * (z * (s b ^ n)⁻¹) ∈ K := by
    apply (QuotientGroup.eq_one_iff _).mp
    change p _ = 1
    have h (w) : p (s w) = w := hs w
    rw [map_mul,map_inv,h,map_mul,map_inv,map_pow,h,← hb,mul_inv_cancel_right,inv_mul_cancel]
  exact ⟨_,Set.mul_mem_mul (Set.mem_image_of_mem s ha) sub,s b,by
    rw [mul_inv_cancel_left,inv_mul_cancel_right]⟩

variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group E] [TopologicalSpace E] [IsTopologicalGroup E] {q : E →* G}

theorem lift_mod_center (ext : Extension q) (fg : AlmostFG (Subgroup.center G))
    {S : Set G} (bd : CompactModulo (Subgroup.center G) S) :
    CompactModulo (Subgroup.center E) (q ⁻¹' S) := by
  let _ : Finite q.ker := ext.finite
  let _ : CommGroup (Subgroup.center G) :=
    { (inferInstance : Group (Subgroup.center G)) with
      mul_comm := fun a b => Subtype.ext (Subgroup.mem_center_iff.mp b.property a) }
  obtain ⟨C,cp,hC⟩ := compact_power_cosets fg (Nat.card_pos (α := q.ker))
  obtain ⟨B,hB,h⟩ := bd
  refine ⟨_,(proper ext).isCompact_preimage (hB.mul (cp.image continuous_subtype_val)),?_⟩
  intro e he
  obtain ⟨d,hd,z,hz,eq⟩ := h he
  obtain ⟨a,ha,b,hb⟩ := hC ⟨z,hz⟩
  obtain ⟨u,hu⟩ := ext.onto b.val
  let v := u ^ Nat.card q.ker
  refine ⟨e*v⁻¹,?_,v,central_power ext (hu.symm ▸ b.property),inv_mul_cancel_right _ _⟩
  change q (e*v⁻¹) ∈ B * (Subtype.val '' C)
  change d*z = q e at eq
  have hz' : a.val * b.val ^ Nat.card q.ker = z := congrArg Subtype.val hb
  rw [map_mul,map_inv,← eq,← hz',show q v = b.val ^ Nat.card q.ker by simp only [v,map_pow,hu],
    ← mul_assoc,mul_inv_cancel_right]
  exact Set.mul_mem_mul hd (Set.mem_image_of_mem Subtype.val ha)

end CuspidalInduction.Cover
