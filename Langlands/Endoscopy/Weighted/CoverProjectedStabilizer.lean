import Langlands.Endoscopy.Weighted.CoverProjectedIndex

/-! # The kernel contribution to the projected stabilizer index -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.CentralProjection
open ActionOrbital

variable {G H A : Type*} [Group G] [Group H] [Group A]

/-- The part of an index lost under projection is the index in the kernel.
This does not require normality of the smaller subgroup. -/
theorem projected_index_factor (q : G →* A) {L U : Subgroup G} (h : L ≤ U) :
    L.relIndex U = L.relIndex (q.ker ⊓ U) * (L.map q).relIndex (U.map q) := by
  let P := (L.map q).comap q
  have hl : L ≤ P := Subgroup.le_comap_map q L
  have hk : q.ker ⊓ U ≤ P ⊓ U := by
    refine inf_le_inf_right _ ?_
    intro x hx
    change q x ∈ L.map q
    rw [MonoidHom.mem_ker.mp hx]
    exact (L.map q).one_mem
  let e := Subgroup.quotientSubgroupOfEmbeddingOfLE L hk
  have hs : Function.Surjective e := by
    intro y
    induction y using Quotient.inductionOn with
    | _ y =>
      obtain ⟨l, hl', he⟩ := (show q y.val ∈ L.map q from y.property.1)
      have hn : y.val * l⁻¹ ∈ q.ker := by
        rw [MonoidHom.mem_ker, map_mul, map_inv, he, mul_inv_cancel]
      let x : ↥(q.ker ⊓ U) :=
        ⟨y.val * l⁻¹, hn, U.mul_mem y.property.2 (U.inv_mem (h hl'))⟩
      refine ⟨Quotient.mk _ x, QuotientGroup.eq.mpr ?_⟩
      change (y.val * l⁻¹)⁻¹ * y.val ∈ L
      rwa [mul_inv_rev, inv_inv, inv_mul_cancel_right]
  have he : L.relIndex (q.ker ⊓ U) = L.relIndex (P ⊓ U) :=
    Nat.card_congr (Equiv.ofBijective e ⟨e.injective, hs⟩)
  rw [he, ← Subgroup.relIndex_comap, Subgroup.relIndex_inf_mul_relIndex, inf_of_le_left hl]

variable [TopologicalSpace G] [TopologicalSpace H]
  {j : H →* G} {T : Subgroup G} {S : Subgroup H} {a : G}
  {K : OpenSubgroup G} {J : OpenSubgroup H}

/-- The pullback of a compact set is compact as soon as one compact
open level has compact preimage. -/
theorem compact_preimage_of_level [IsTopologicalGroup G] [IsTopologicalGroup H] [T2Space G]
    (hc : Continuous j) (level : ∀ h, h ∈ J ↔ j h ∈ K) (hJ : IsCompact (J : Set H))
    {C : Set G} (hC : IsCompact C) : IsCompact (j ⁻¹' C) := by
  let O (g : G) := (fun x => g⁻¹ * x) ⁻¹' (K : Set G)
  have ho (g : G) : IsOpen (O g) := K.isOpen.preimage (by fun_prop)
  obtain ⟨s, hs⟩ := hC.elim_finite_subcover O ho (by
    intro x _
    exact Set.mem_iUnion.mpr ⟨x, show x⁻¹ * x ∈ K by rw [inv_mul_cancel]; exact K.one_mem⟩)
  have hi (g : G) : IsCompact (j ⁻¹' O g) := by
    rcases (j ⁻¹' O g).eq_empty_or_nonempty with he | ⟨h,hh⟩
    · rw [he]
      exact isCompact_empty
    change g⁻¹ * j h ∈ K at hh
    have he : j ⁻¹' O g = (Homeomorph.mulLeft h⁻¹) ⁻¹' (J : Set H) := by
      ext b
      change g⁻¹ * j b ∈ K ↔ h⁻¹ * b ∈ J
      rw [level, map_mul, map_inv]
      constructor
      · intro hb
        simpa only [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] using!
          K.mul_mem (K.inv_mem hh) hb
      · intro hb
        simpa only [mul_assoc, mul_inv_cancel_left] using! K.mul_mem hh hb
    rw [he]
    exact (Homeomorph.mulLeft h⁻¹).isCompact_preimage.mpr hJ
  refine (s.isCompact_biUnion (fun g _ => hi g)).of_isClosed_subset (hC.isClosed.preimage hc) ?_
  intro h hh
  obtain ⟨g, hg, hmem⟩ := Set.mem_iUnion₂.mp (hs hh)
  exact Set.mem_iUnion₂.mpr ⟨g, hg, hmem⟩

namespace StabilizerUnits
variable (D : StabilizerUnits T S) (hs : IsStabilizer j T S a)

/-- The homomorphism of stabilizers at the specified transporter. -/
def liftMap : S →* T :=
  ((MulAut.conj a).toMonoidHom.comp (j.comp S.subtype)).codRestrict T
    fun h => (hs h.val).mp h.property

omit [TopologicalSpace G] [TopologicalSpace H] in
theorem liftMap_apply (h : S) : (liftMap hs h).val = a * j h.val * a⁻¹ := rfl

theorem comap_level (level : ∀ h, h ∈ J ↔ j h ∈ K) :
    (cosetStabilizer G T K.toSubgroup a).comap (liftMap hs) = J.toSubgroup.subgroupOf S := by
  ext h
  change a⁻¹ * (liftMap hs h).val * (a⁻¹)⁻¹ ∈ K ↔ h.val ∈ J
  rw [level, liftMap_apply, show a⁻¹ * (a * j h.val * a⁻¹) * (a⁻¹)⁻¹ = j h.val by group]

variable [T2Space G] [IsTopologicalGroup G] [IsTopologicalGroup H]

theorem comap_largest (ht : IsClosed (T : Set G)) (hc : Continuous j)
    (level : ∀ h, h ∈ J ↔ j h ∈ K) (hJ : IsCompact (J : Set H)) :
    D.U.comap (liftMap hs) = D.V := by
  have hS : IsClosed (S : Set H) := by
    rw [show (S : Set H) = (fun h => a * j h * a⁻¹) ⁻¹' (T : Set G) from Set.ext hs]
    exact ht.preimage (by fun_prop)
  apply le_antisymm
  · apply D.largest'
    have hu := D.compact.image (continuous_subtype_val : Continuous (Subtype.val : T → G))
    have he : (D.U.comap (liftMap hs) : Set S) = (Subtype.val : S → H) ⁻¹'
        (j ⁻¹' ((Homeomorph.mulLeft a) ⁻¹' ((Homeomorph.mulRight a⁻¹) ⁻¹'
          (Subtype.val '' (D.U : Set T))))) := by
      ext h
      change liftMap hs h ∈ D.U ↔ (liftMap hs h).val ∈ Subtype.val '' (D.U : Set T)
      refine ⟨fun hh => ⟨_, hh, rfl⟩, ?_⟩
      rintro ⟨x, hx, he⟩
      exact (Subtype.ext he : x = liftMap hs h) ▸ hx
    rw [he]
    exact hS.isClosedEmbedding_subtypeVal.isCompact_preimage
      (compact_preimage_of_level hc level hJ ((Homeomorph.mulLeft a).isCompact_preimage.mpr
        ((Homeomorph.mulRight a⁻¹).isCompact_preimage.mpr hu)))
  · apply Subgroup.map_le_iff_le_comap.mp
    apply D.largest
    apply D.compact'.image
    exact (show Continuous (fun x : S => a * j x.val * a⁻¹) by fun_prop).subtype_mk _

include hs in
theorem original_factor (ht : IsClosed (T : Set G)) (hc : Continuous j)
    (level : ∀ h, h ∈ J ↔ j h ∈ K) (hK : IsCompact (K : Set G)) (hJ : IsCompact (J : Set H))
    (q : G →* A) (hk : q.ker = j.range) :
    D.original K a = D.covering J *
      (projectedLevel q T a K).relIndex
        (D.U.map (q.comp ((MulAut.conj a⁻¹).toMonoidHom.comp T.subtype))) := by
  let f := q.comp ((MulAut.conj a⁻¹).toMonoidHom.comp T.subtype)
  have hr : (liftMap hs).range = f.ker := by
    ext t
    rw [MonoidHom.mem_ker]
    change _ ↔ q (a⁻¹ * t.val * (a⁻¹)⁻¹) = 1
    rw [← MonoidHom.mem_ker, hk, inv_inv]
    constructor
    · rintro ⟨h, rfl⟩
      exact ⟨h.val, by rw [liftMap_apply]; group⟩
    · rintro ⟨h, he⟩
      have ha : a * j h * a⁻¹ = t.val := by rw [he]; group
      exact ⟨⟨h, (hs h).mpr (ha.symm ▸ t.property)⟩, Subtype.ext ha⟩
  have hm : D.V.map (liftMap hs) = f.ker ⊓ D.U := by
    rw [← D.comap_largest hs ht hc level hJ, Subgroup.map_comap_eq, hr, inf_comm]
  have hl : cosetStabilizer G T K.toSubgroup a ≤ D.U := by
    apply D.largest
    exact ht.isClosedEmbedding_subtypeVal.isCompact_preimage
      ((Homeomorph.mulLeft a⁻¹).isCompact_preimage.mpr
        ((Homeomorph.mulRight (a⁻¹)⁻¹).isCompact_preimage.mpr hK))
  unfold original covering
  rw [projected_index_factor f hl, ← hm, ← Subgroup.relIndex_comap, comap_level hs level]
  rfl

end StabilizerUnits
end Langlands.Endoscopy.Weighted.CentralProjection
