import Langlands.Endoscopy.Weighted.CoverProjectedStabilizer

/-! # Compact mass in the quotient by the covering image -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.CentralProjection
open ActionOrbital
open scoped NNReal

variable {G H A : Type*} [Group G] [Group H] [Group A]

/-- Ratio of the volumes of two commensurable subgroups in the quotient,
expressed using only the indices of their intersection. -/
def projectedMass (P M : Subgroup A) : ℝ≥0 :=
  (M.relIndex P : ℝ≥0) / (P.relIndex M : ℝ≥0)

theorem projectedMass_of_level {P M E : Subgroup A} (hp : E ≤ P) (hm : E ≤ M)
    {n : ℕ} (hn : n * E.relIndex M ≠ 0) :
    (↑(E.relIndex P * n) : ℝ≥0) / ↑(n * E.relIndex M) = projectedMass P M := by
  have h₁ : E.relIndex P = E.relIndex (P ⊓ M) * M.relIndex P := by
    rw [← Subgroup.inf_relIndex_left P M]
    exact (Subgroup.relIndex_mul_relIndex _ _ _ (le_inf hp hm) inf_le_left).symm
  have h₂ : E.relIndex M = E.relIndex (P ⊓ M) * P.relIndex M := by
    rw [← Subgroup.inf_relIndex_right P M]
    exact (Subgroup.relIndex_mul_relIndex _ _ _ (le_inf hp hm) inf_le_right).symm
  rw [h₂, ← mul_assoc] at hn
  have hz : ((n * E.relIndex (P ⊓ M) : ℕ) : ℝ≥0) ≠ 0 :=
    Nat.cast_ne_zero.mpr (left_ne_zero_of_mul hn)
  rw [mul_comm _ n, h₁, h₂, ← mul_assoc, ← mul_assoc,
    Nat.cast_mul _ (M.relIndex P), Nat.cast_mul _ (P.relIndex M),
    mul_div_mul_left _ _ hz]
  rfl

namespace StabilizerUnits
variable [TopologicalSpace G] [TopologicalSpace H] [IsTopologicalGroup G]
  [IsTopologicalGroup H] {j : H →* G} {T : Subgroup G} {S : Subgroup H} {a : G}
  {K : OpenSubgroup G} {J : OpenSubgroup H} (D : StabilizerUnits T S)

omit [IsTopologicalGroup H] in
theorem original_pos (K : OpenSubgroup G) (a : G) : 0 < D.original K a := by
  let L := cosetStabilizer G T K.toSubgroup a
  have ho : IsOpen (L : Set T) :=
    K.isOpen.preimage (show Continuous (fun t : T => a⁻¹ * t.val * (a⁻¹)⁻¹) by fun_prop)
  have : CompactSpace D.U := isCompact_iff_compactSpace.mp D.compact
  have := Subgroup.quotient_finite_of_isOpen (L.subgroupOf D.U) (Subgroup.subgroupOf_isOpen D.U L ho)
  have : (L.subgroupOf D.U).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  exact Nat.pos_of_ne_zero (Subgroup.FiniteIndex.index_ne_zero (H := L.subgroupOf D.U))

variable [T2Space G]

/-- The covering mass only uses the two projected compact groups. In
particular the right hand side does not involve the transporter or the
covering stabilizer. -/
theorem intrinsic (hs : IsStabilizer j T S a) (ht : IsClosed (T : Set G)) (hc : Continuous j)
    (level : ∀ h, h ∈ J ↔ j h ∈ K) (hK : IsCompact (K : Set G)) (hJ : IsCompact (J : Set H))
    (q : G →* A) (hk : q.ker = j.range) (hcomm : ∀ g t : G, g * t * g⁻¹ * t⁻¹ ∈ j.range) :
    (↑(Nat.card (unitPieces j T a K J) * D.covering J) : ℝ≥0) / ↑(D.original K a) =
      projectedMass (K.toSubgroup.map q) (D.U.map (q.comp T.subtype)) := by
  let f := q.comp ((MulAut.conj a⁻¹).toMonoidHom.comp T.subtype)
  have hf : f = q.comp T.subtype := by
    ext t
    have h := hcomm a⁻¹ t.val
    rw [← hk, MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one] at h
    exact h
  have hl : cosetStabilizer G T K.toSubgroup a ≤ D.U := by
    apply D.largest
    exact ht.isClosedEmbedding_subtypeVal.isCompact_preimage
      ((Homeomorph.mulLeft a⁻¹).isCompact_preimage.mpr
        ((Homeomorph.mulRight (a⁻¹)⁻¹).isCompact_preimage.mpr hK))
  have hu : projectedLevel q T a K ≤ D.U.map f := Subgroup.map_mono hl
  have ho : D.original K a = D.covering J * (projectedLevel q T a K).relIndex (D.U.map f) :=
    D.original_factor hs ht hc level hK hJ q hk
  rw [UnitPieces.card_projected q hk level, ho, ← hf]
  exact projectedMass_of_level (projectedLevel_le q T a K) hu
    (ho ▸ (D.original_pos K a).ne')

end StabilizerUnits
end Langlands.Endoscopy.Weighted.CentralProjection
