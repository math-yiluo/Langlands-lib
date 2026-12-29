import Langlands.Endoscopy.Weighted.RationalOrbitCells
import Langlands.Endoscopy.Weighted.CompactCellLabels

/-! # Stabilizers and compact labels of rational orbit cells -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.LangSubgroup.RationalChart
open MulAction ActionOrbital
universe u v w r s t l
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

variable {G : Type u} [Group G] {S : LangSubgroup G} {J : Type u} [CommGroup J]
  {F : Type v} [Field F] {D : LieSumData.{v,w,r,s,t,l} F} {K : Subgroup D.G}
  {X : Type*} [MulAction G X] (P : S.RationalChart J D K X)

private theorem exists_conjugate (c : D.C) (z : stabilizer D.G (D.point c)) :
    ∃ a, P.embed a * P.transporter c = P.sample c z.val := by
  rw [← P.move_iff, P.transport, P.image_sample,
    mem_stabilizer_iff.mp ((stabilizer D.G (D.point c)).inv_mem z.property)]

/-- Conjugation by a transporter takes the rational stabilizer into the
geometric centralizer. -/
def conjugate (c : D.C) : stabilizer D.G (D.point c) →* J where
  toFun z := (P.exists_conjugate c z).choose
  map_one' := by
    apply P.inj
    apply mul_right_cancel (b := P.transporter c)
    rw [(P.exists_conjugate c 1).choose_spec, sample, Subgroup.coe_one, map_one, map_one,
      mul_one, one_mul]
  map_mul' z w := by
    apply P.inj
    apply mul_right_cancel (b := P.transporter c)
    rw [(P.exists_conjugate c (z * w)).choose_spec, map_mul, mul_assoc,
      (P.exists_conjugate c w).choose_spec]
    simp only [sample, Subgroup.coe_mul, map_mul]
    rw [← mul_assoc (P.embed _), (P.exists_conjugate c z).choose_spec, sample, mul_assoc]

theorem conjugate_mul (c : D.C) (z : stabilizer D.G (D.point c)) :
    P.embed (P.conjugate c z) * P.transporter c = P.transporter c * P.extend z.val :=
  (P.exists_conjugate c z).choose_spec

theorem conjugate_injective (h : Function.Injective P.extend) (c : D.C) :
    Function.Injective (P.conjugate c) := by
  intro z w hz
  have he := P.conjugate_mul c z
  rw [hz, P.conjugate_mul] at he
  exact Subtype.ext (h (mul_left_cancel he.symm))

/-- Stabilizer at the fixed integral level of the sample for $g$. -/
def sampleLevel (c : D.C) (g : D.G) : Subgroup J :=
  (stabilizer G (QuotientGroup.mk (P.sample c g) : G ⧸ S.fixed)).comap P.embed

theorem sampleLevel_eq (c : D.C) (g : D.G) : P.sampleLevel c g =
    (cosetStabilizer D.G (stabilizer D.G (D.point c)) K g).map (P.conjugate c) := by
  apply Subgroup.ext
  intro a
  change (QuotientGroup.mk (P.embed a * P.sample c g) : G ⧸ S.fixed) =
    QuotientGroup.mk (P.sample c g) ↔ _
  constructor
  · intro h
    obtain ⟨k, hk, he⟩ := P.fixed_level _ (QuotientGroup.eq.mp h.symm)
    have hh : P.embed a * P.sample c g = P.sample c (g * k) := by
      rw [show P.sample c (g * k) = P.sample c g * P.extend k by
        rw [sample, sample, map_mul, mul_assoc], he, mul_inv_cancel_left]
    have hi := (P.move_iff _ _).mpr ⟨a, hh⟩
    rw [P.image_sample, P.image_sample] at hi
    have hz : g * k * g⁻¹ ∈ stabilizer D.G (D.point c) := by
      rw [mem_stabilizer_iff, mul_smul, P.injective hi, smul_inv_smul]
    let z : stabilizer D.G (D.point c) := ⟨_, hz⟩
    refine ⟨z, ?_, ?_⟩
    · change g⁻¹ * (g * k * g⁻¹) * (g⁻¹)⁻¹ ∈ K
      rwa [inv_inv, mul_assoc, inv_mul_cancel_right, inv_mul_cancel_left]
    · apply P.inj
      apply mul_right_cancel (b := P.transporter c)
      rw [P.conjugate_mul, show z.val = g * k * g⁻¹ from rfl, map_mul, map_inv,
        ← mul_assoc, ← show P.embed a * P.sample c g = P.transporter c * P.extend (g * k) from hh,
        sample, mul_assoc, mul_inv_cancel_right]
  · rintro ⟨z, hz, rfl⟩
    have hk : g⁻¹ * z.val * g ∈ K := by
      change g⁻¹ * z.val * (g⁻¹)⁻¹ ∈ K at hz
      rwa [inv_inv] at hz
    have he : P.embed (P.conjugate c z) * P.sample c g =
        P.sample c g * P.extend (g⁻¹ * z.val * g) := by
      rw [sample, ← mul_assoc, P.conjugate_mul, mul_assoc, mul_assoc, ← map_mul, ← map_mul,
        ← mul_assoc g, mul_inv_cancel_left]
    rw [he, QuotientGroup.mk_mul_of_mem _ (P.level _ hk)]

variable {c : D.C} (U : D.UnitCosets c) (hK : K = U.K.toSubgroup)

include hK in
theorem sampleLevel_le (g : D.G) : P.sampleLevel c g ≤ U.T.map (P.conjugate c) := by
  subst K
  rw [P.sampleLevel_eq]
  exact Subgroup.map_mono
    (TranslationLattice.stabilizer_le U.K (D.closed c) U.compact U.maximal g)

/-- The compact labels used to compute the local volume coincide with the
quotient by the geometric sample stabilizer inside the transported compact. -/
def compactEquiv (hi : Function.Injective P.extend) (g : D.G) :
    U.CompactOrbit g ≃
      (U.T.map (P.conjugate c) ⧸ (P.sampleLevel c g).subgroupOf (U.T.map (P.conjugate c))) := by
  subst K
  let e := U.T.equivMapOfInjective (P.conjugate c) (P.conjugate_injective hi c)
  refine Quotient.congr e.toEquiv ?_
  intro x y
  rw [QuotientGroup.leftRel_apply, QuotientGroup.leftRel_apply]
  change x⁻¹ * y ∈ _ ↔ (e x)⁻¹ * e y ∈ _
  rw [← map_inv, ← map_mul, P.sampleLevel_eq]
  let L := cosetStabilizer D.G (stabilizer D.G (D.point c)) U.K.toSubgroup g
  change (x⁻¹ * y : U.T).val ∈ L ↔
    P.conjugate c (x⁻¹ * y : U.T).val ∈ L.map (P.conjugate c)
  exact (Subgroup.mem_map_iff_mem (P.conjugate_injective hi c)).symm

include hK in
theorem sampleLevel_index (hi : Function.Injective P.extend) (g : D.G) :
    (P.sampleLevel c g).relIndex (U.T.map (P.conjugate c)) = Nat.card (U.CompactOrbit g) :=
  (Nat.card_congr (P.compactEquiv U hK hi g)).symm

include hK in
theorem sampleLevel_index_ne_zero (hi : Function.Injective P.extend) (g : D.G) :
    (P.sampleLevel c g).relIndex (U.T.map (P.conjugate c)) ≠ 0 := by
  rw [P.sampleLevel_index U hK hi]
  let := U.finite_compactOrbit g
  exact Nat.card_pos.ne'

end Langlands.Endoscopy.Weighted.LangSubgroup.RationalChart
