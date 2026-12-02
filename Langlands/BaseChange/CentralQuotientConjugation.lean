import Mathlib.Tactic.Group
import Mathlib.Topology.Algebra.Group.Quotient

/-! # Conjugation by central cosets -/

namespace Langlands.BaseChange

variable {G : Type*} [Group G]

/-- Conjugation by a chosen representative of `gZ` agrees with conjugation by `g`. -/
theorem centralQuotient_out_conj (g x : G) :
    (QuotientGroup.mk g : G ⧸ Subgroup.center G).out * x *
        (QuotientGroup.mk g : G ⧸ Subgroup.center G).out⁻¹ = g * x * g⁻¹ := by
  set a := (QuotientGroup.mk g : G ⧸ Subgroup.center G).out
  have ha : a⁻¹ * g ∈ Subgroup.center G :=
    QuotientGroup.leftRel_apply.mp (Quotient.exact (Quotient.out_eq (QuotientGroup.mk g)))
  have hc := Subgroup.mem_center_iff.mp ha x
  calc
    _ = a * (x * (a⁻¹ * g)) * g⁻¹ := by group
    _ = g * x * g⁻¹ := by
      rw [hc]
      group

variable [TopologicalSpace G] [IsTopologicalGroup G]

/-- Conjugation by representatives of central cosets is jointly continuous in the coset and
in the conjugated element. -/
theorem continuous_centralQuotient_out_conj :
    Continuous (fun p : (G ⧸ Subgroup.center G) × G => p.1.out * p.2 * p.1.out⁻¹) := by
  apply ((QuotientGroup.isOpenQuotientMap_mk (N := Subgroup.center G)).prodMap
    (IsOpenQuotientMap.id (X := G))).isQuotientMap.continuous_iff.mpr
  have he : (fun p : (G ⧸ Subgroup.center G) × G => p.1.out * p.2 * p.1.out⁻¹) ∘
      Prod.map QuotientGroup.mk id = fun p : G × G => p.1 * p.2 * p.1⁻¹ := by
    funext p
    exact centralQuotient_out_conj p.1 p.2
  rw [he]
  exact (continuous_fst.mul continuous_snd).mul continuous_fst.inv

end Langlands.BaseChange
