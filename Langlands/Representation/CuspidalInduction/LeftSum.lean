import Langlands.Representation.CuspidalInduction.LeftEquiv

/-! The actual inclusion sum on G/H. Evaluating at any representative
g of the coset gives π(g) f(g). Inversion identifies this operator
with the compact induction coset sum, including the bijectivity assertion. -/
noncomputable section
namespace CuspidalInduction.LeftModel
universe uk
variable {κ : Type uk} [Field κ]
open Langlands Langlands.Induction
variable {G W : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup W] [Module κ W] (H : Subgroup G) (ho : IsOpen (H : Set G))
    (σ : Representation κ H W)

variable {V : Type*} [AddCommGroup V] [Module κ V] {π : Representation κ G V}
    (U : Subrepresentation (π.comp H.subtype))

def term (f : space H U.toRepresentation) (t : G ⧸ H) : V := π t.out (f.val t.out).val

omit [IsTopologicalGroup G] [TopologicalSpace G] in
theorem term_mk (f : space H U.toRepresentation) (g : G) :
    term H U f (QuotientGroup.mk g) = π g (f.val g).val := by
  let t : G ⧸ H := QuotientGroup.mk g
  have e : (QuotientGroup.mk g : G ⧸ H) = QuotientGroup.mk t.out :=
    (show (QuotientGroup.mk t.out : G ⧸ H) = t from Quotient.out_eq t).symm
  let a : H := ⟨_,QuotientGroup.eq.mp e⟩
  have eq : g*a.val = t.out := mul_inv_cancel_left _ _
  have c := f.property.1 g a
  rw [eq] at c
  change π t.out (f.val t.out).val = _
  rw [c]
  change π t.out (π a.val⁻¹ (f.val g).val) = _
  rw [← Module.End.mul_apply,← map_mul,← eq,mul_inv_cancel_right]

def sum (f : space H U.toRepresentation) : V := ∑ᶠ t, term H U f t

theorem sum_invert (a : CompactFunctions H U.toRepresentation) :
    sum H U (invert H ho U.toRepresentation a) = inducedInclusion π H ho U a := by
  rw [sum,inducedInclusion,cosetSum_apply]
  rw [← finsum_comp_equiv (QuotientGroup.quotientRightRelEquivQuotientLeftRel H)]
  refine finsum_congr fun t => ?_
  obtain ⟨g,rfl⟩ := Quotient.exists_rep t
  change term H U _ (QuotientGroup.mk g⁻¹) = π g⁻¹ (eval H U.toRepresentation a.val g).val
  rw [term_mk]
  change π g⁻¹ (eval H U.toRepresentation a.val (g⁻¹)⁻¹).val = _
  rw [inv_inv]

theorem bijective_iff (sm : IsSmooth U.toRepresentation) :
    Function.Bijective (sum H U) ↔ Function.Bijective (inducedInclusion π H ho U) := by
  have eq : sum H U ∘ invert H ho U.toRepresentation = inducedInclusion π H ho U :=
    funext (sum_invert H ho U)
  have bi := (equivalence H ho U.toRepresentation sm).bijective
  rw [← eq]
  exact (Function.Bijective.of_comp_iff _ bi).symm

end CuspidalInduction.LeftModel
