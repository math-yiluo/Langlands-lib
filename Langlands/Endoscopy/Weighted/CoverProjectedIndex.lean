import Langlands.Endoscopy.Weighted.CoverUnitIndex

/-! # The index of the unit orbit partition modulo the covering image -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.CentralProjection
open QuotientIntegration ActionOrbital

variable {G H A : Type*} [Group G] [Group H] [Group A]
  [TopologicalSpace G] [TopologicalSpace H]
  (q : G →* A) (T : Subgroup G) (a : G) (K : OpenSubgroup G)

/-- Image in the quotient of the stabilizer of `a K`, conjugated into `K`. -/
def projectedLevel : Subgroup A :=
  (cosetStabilizer G T K.toSubgroup a).map
    (q.comp ((MulAut.conj a⁻¹).toMonoidHom.comp T.subtype))

theorem projectedLevel_mem (x : A) :
    x ∈ projectedLevel q T a K ↔ ∃ b ∈ K, a * b * a⁻¹ ∈ T ∧ q b = x := by
  constructor
  · rintro ⟨t, ht, rfl⟩
    refine ⟨MulAut.conj a⁻¹ t.val, ht, ?_, rfl⟩
    rw [MulAut.conj_apply, show a * (a⁻¹ * t.val * (a⁻¹)⁻¹) * a⁻¹ = t.val by group]
    exact t.property
  · rintro ⟨b, hb, ht, rfl⟩
    let t : T := ⟨a * b * a⁻¹, ht⟩
    have he : MulAut.conj a⁻¹ t.val = b := by
      change a⁻¹ * (a * b * a⁻¹) * (a⁻¹)⁻¹ = b
      group
    exact ⟨t, show MulAut.conj a⁻¹ t.val ∈ K by rwa [he], congrArg q he⟩

theorem projectedLevel_le : projectedLevel q T a K ≤ K.toSubgroup.map q := by
  intro x hx
  obtain ⟨b, hb, _, he⟩ := (projectedLevel_mem q T a K x).mp hx
  exact ⟨b, hb, he⟩

variable {T a K} {j : H →* G} {J : OpenSubgroup H}

namespace UnitPieces

variable [IsTopologicalGroup G] (hk : q.ker = j.range) (level : ∀ h, h ∈ J ↔ j h ∈ K)

include hk level in
theorem piece_eq (k l : G) (hk₀ : k ∈ K) (hl₀ : l ∈ K) :
    unitPiece j T a J k = unitPiece j T a J l ↔
      q (k * l⁻¹) ∈ projectedLevel q T a K := by
  rw [projectedLevel_mem]
  constructor
  · intro he
    have hp : leftQuotientMap T (a * k) ∈ unitPiece j T a J l :=
      he ▸ (mem (j := j) (T := T) (a := a) (J := J) k)
    obtain ⟨h, hh, hh'⟩ := hp
    change (Quotient.mk _ (a * l * j h) : LeftQuotient T) = Quotient.mk _ (a * k) at hh'
    rw [Quotient.eq, QuotientGroup.rightRel_apply] at hh'
    refine ⟨k * (l * j h)⁻¹, K.mul_mem hk₀ (K.inv_mem (K.mul_mem hl₀ ((level h).mp hh))), ?_, ?_⟩
    · rw [show a * (k * (l * j h)⁻¹) * a⁻¹ = a * k * (a * l * j h)⁻¹ by group]
      exact hh'
    · have hz : q (j h) = 1 := MonoidHom.mem_ker.mp (hk.symm ▸ (show j h ∈ j.range from ⟨h,rfl⟩))
      simp only [map_mul, map_inv, hz, mul_one]
  · rintro ⟨b, hb, ht, he⟩
    have hr : l⁻¹ * b⁻¹ * k ∈ j.range := by
      rw [← hk, MonoidHom.mem_ker, map_mul, map_mul, map_inv, map_inv, he, map_mul, map_inv]
      group
    obtain ⟨h, hh⟩ := hr
    have hj := (level h).mpr (hh.symm ▸ K.mul_mem (K.mul_mem (K.inv_mem hl₀) (K.inv_mem hb)) hk₀)
    have hp : leftQuotientMap T (a * k) ∈ unitPiece j T a J l := by
      refine ⟨h, hj, ?_⟩
      change (Quotient.mk _ (a * l * j h) : LeftQuotient T) = Quotient.mk _ (a * k)
      rw [Quotient.eq, QuotientGroup.rightRel_apply, hh,
        show a * k * (a * l * (l⁻¹ * b⁻¹ * k))⁻¹ = a * b * a⁻¹ by group]
      exact ht
    let p : unitPieces j T a K J := ⟨_, k, hk₀, rfl⟩
    let r : unitPieces j T a K J := ⟨_, l, hl₀, rfl⟩
    have heq : p = r := by
      by_contra hn
      exact Set.disjoint_left.mp (disjoint hn) (mem k) hp
    exact congrArg Subtype.val heq

include hk level in
/-- Counting the distinct unit orbits only requires a relative index in
the quotient group. The quotient itself need not be finite. -/
theorem card_projected (T : Subgroup G) (a : G) :
    Nat.card (unitPieces j T a K J) =
      (projectedLevel q T a K).relIndex (K.toSubgroup.map q) := by
  let L := (projectedLevel q T a K).comap q
  let f : K.toSubgroup → unitPieces j T a K J :=
    fun k => ⟨_, k.val⁻¹, K.inv_mem k.property, rfl⟩
  have hf (k l : K.toSubgroup) : f k = f l ↔ k⁻¹ * l ∈ L.subgroupOf K.toSubgroup := by
    rw [Subtype.ext_iff]
    change unitPiece j T a J k.val⁻¹ = unitPiece j T a J l.val⁻¹ ↔
      q (k.val⁻¹ * l.val) ∈ projectedLevel q T a K
    rw [piece_eq q hk level _ _ (K.inv_mem k.property) (K.inv_mem l.property), inv_inv]
  let g : (K.toSubgroup ⧸ L.subgroupOf K.toSubgroup) → unitPieces j T a K J :=
    Quotient.lift f (fun k l h => (hf k l).mpr (QuotientGroup.leftRel_apply.mp h))
  have hi : Function.Injective g := by
    intro k l
    induction k using Quotient.inductionOn with
    | _ k =>
      induction l using Quotient.inductionOn with
      | _ l => exact fun h => QuotientGroup.eq.mpr ((hf k l).mp h)
  have hs : Function.Surjective g := by
    rintro ⟨_, k, hk₀, rfl⟩
    refine ⟨Quotient.mk _ (⟨k⁻¹, K.inv_mem hk₀⟩ : K.toSubgroup), Subtype.ext ?_⟩
    change unitPiece j T a J (k⁻¹)⁻¹ = _
    rw [inv_inv]
  rw [← Subgroup.relIndex_comap]
  exact Nat.card_congr (Equiv.ofBijective g ⟨hi,hs⟩).symm

end UnitPieces
end Langlands.Endoscopy.Weighted.CentralProjection
