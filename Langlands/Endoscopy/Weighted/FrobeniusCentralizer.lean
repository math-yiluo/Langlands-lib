import Langlands.Endoscopy.Weighted.CentralizerClassMass

/-! # Degree-zero lifts of Frobenius-fixed centralizer classes -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

/-- A geometric centralizer with Frobenius, a stable principal subgroup and a
subgroup of degree zero. Each degree has a Frobenius-fixed representative. -/
structure FrobeniusCentralizer (J : Type u) [CommGroup J] where
  frob : J →* J
  principal : Subgroup J
  stable : ∀ {x}, x ∈ principal → frob x ∈ principal
  zeroDegree : Subgroup J
  principal_zero : principal ≤ zeroDegree
  full : zeroDegree ⊔ (MonoidHom.id J / frob).ker = ⊤

namespace FrobeniusCentralizer
variable {J : Type u} [CommGroup J] (A : FrobeniusCentralizer J)

def boundary : J →* J := MonoidHom.id J / A.frob

/-- Fixed elements of degree zero. -/
def fixed : Subgroup J := A.zeroDegree ⊓ A.boundary.ker

/-- Degree-zero elements fixed modulo the principal subgroup. -/
def lifts : Subgroup J := A.zeroDegree ⊓ A.principal.comap A.boundary

theorem principal_le : A.principal ≤ A.lifts :=
  le_inf A.principal_zero fun _ hx => A.principal.div_mem hx (A.stable hx)

theorem fixed_le : A.fixed ≤ A.lifts :=
  inf_le_inf_left _ (A.principal.ker_le_comap A.boundary)

/-- Map from principal coinvariants to ambient coinvariants. -/
def coinvariantMap :
    A.principal ⧸ (A.principal.map A.boundary).subgroupOf A.principal →* J ⧸ A.boundary.range :=
  QuotientGroup.map _ _ A.principal.subtype fun _ hx => A.principal.map_le_range A.boundary hx

theorem kernel_card : Nat.card A.coinvariantMap.ker =
    (A.principal.map A.boundary).relIndex (A.boundary.range ⊓ A.principal) := by
  rw [coinvariantMap, QuotientGroup.ker_map, ← Subgroup.relIndex_ker, QuotientGroup.ker_mk',
    ← Subgroup.relIndex_subgroupOf (show A.boundary.range ⊓ A.principal ≤ A.principal from inf_le_right),
    Subgroup.inf_subgroupOf_right]
  rfl

theorem map_lifts : A.lifts.map A.boundary = A.boundary.range ⊓ A.principal := by
  apply le_antisymm (le_inf (A.lifts.map_le_range _) (Subgroup.map_le_iff_le_comap.mpr inf_le_right))
  rintro _ ⟨⟨x, rfl⟩, h⟩
  have hx : x ∈ A.zeroDegree ⊔ A.boundary.ker := by rw [boundary, A.full]; trivial
  obtain ⟨y, hy, t, ht, rfl⟩ := Subgroup.mem_sup.mp hx
  have he : A.boundary (y * t) = A.boundary y := by rw [map_mul, MonoidHom.mem_ker.mp ht, mul_one]
  rw [he] at h
  exact ⟨y, ⟨hy, h⟩, he.symm⟩

theorem kernel_index : (A.principal ⊔ A.fixed).relIndex A.lifts = Nat.card A.coinvariantMap.ker := by
  have hi : A.boundary.ker ⊓ A.lifts = A.fixed := by
    rw [lifts, inf_left_comm, inf_eq_left.mpr (A.principal.ker_le_comap _)]
    rfl
  rw [A.kernel_card, ← A.map_lifts, ← Subgroup.relIndex_comap, Subgroup.comap_map_eq,
    ← Subgroup.inf_relIndex_right (A.principal ⊔ A.boundary.ker),
    sup_inf_assoc_of_le _ A.principal_le, hi]

/-- The class index among all lifts already includes the multiplicity from
principal coinvariants. -/
theorem class_index {K : Subgroup J} (hk : K ≤ A.fixed) :
    (A.principal ⊔ K).relIndex A.lifts =
      Nat.card A.coinvariantMap.ker * (A.principal ⊓ A.fixed ⊔ K).relIndex A.fixed := by
  have hs : A.principal ⊔ A.fixed = (A.principal ⊔ K) ⊔ A.fixed := by
    rw [sup_assoc, sup_eq_right.mpr hk]
  rw [← Subgroup.relIndex_mul_relIndex (A.principal ⊔ K) (A.principal ⊔ A.fixed) A.lifts
    (sup_le_sup_left hk _) (sup_le A.principal_le A.fixed_le), A.kernel_index, mul_comm, hs,
    Subgroup.relIndex_sup_left, ← Subgroup.inf_relIndex_right (A.principal ⊔ K),
    sup_comm A.principal K, sup_inf_assoc_of_le _ hk, sup_comm]

variable (K : Subgroup J) (hk : K ≤ A.fixed)
    (hcl : (A.principal ⊓ A.fixed ⊔ K).relIndex A.fixed ≠ 0)
    (hu : Nat.card ↥(A.principal ⊓ K) ≠ 0)

private theorem units : Nat.card ↥(A.principal.subgroupOf A.lifts ⊓ K.subgroupOf A.lifts) =
    Nat.card ↥(A.principal ⊓ K) :=
  Nat.card_congr (Subgroup.subgroupOfEquivOfLe (show A.principal ⊓ K ≤ A.lifts from
    inf_le_left.trans A.principal_le)).toEquiv

variable [Finite A.coinvariantMap.ker]

/-- Quotient for the action of the full degree-zero lift group. There is no
additional multiplicity in this presentation. -/
def quotient (hk : K ≤ A.fixed) (hcl : (A.principal ⊓ A.fixed ⊔ K).relIndex A.fixed ≠ 0)
    (hu : Nat.card ↥(A.principal ⊓ K) ≠ 0) : CentralizerQuotient A.lifts where
  rational := A.principal.subgroupOf A.lifts
  compact := K.subgroupOf A.lifts
  kernel := PUnit
  classes := by
    rw [← Subgroup.subgroupOf_sup A.principal_le (hk.trans A.fixed_le)]
    rw [← Subgroup.relIndex, A.class_index hk]
    exact mul_ne_zero Nat.card_pos.ne' hcl
  units := by rw [A.units K]; exact hu

theorem quotient_factor : (A.quotient K hk hcl hu).factor =
    (Nat.card A.coinvariantMap.ker : ℂ) * (A.principal ⊓ A.fixed ⊔ K).relIndex A.fixed /
      Nat.card ↥(A.principal ⊓ K) := by
  unfold CentralizerQuotient.factor quotient
  dsimp only
  rw [Nat.card_unique, Nat.cast_one, one_mul, A.units, ← Subgroup.subgroupOf_sup A.principal_le
    (hk.trans A.fixed_le), ← Subgroup.relIndex, A.class_index hk, Nat.cast_mul]

end FrobeniusCentralizer
end Langlands.Endoscopy.Weighted
