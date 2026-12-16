import Langlands.Endoscopy.ECR.WeilCatalog
import Langlands.ClassFieldTheory.Local.GradeReciprocity

/-! # Character pullback through normalized reciprocity for a quadratic extension -/

noncomputable section
namespace Langlands.Endoscopy
open Langlands.LocalFactor CommonClosure NonabelianBrauer
open Langlands.LocalClassField.GradeReciprocity
open Parameter
universe l u v w
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{l} p} {E : Extension F}
    (s : QuadraticWeilLift F E)

namespace Parameter.QuadraticWeilLift

/-- Restriction of the element acting on the left in the Weil conjugation formula. -/
def fieldAction : E.field ≃ₐ[F.Carrier] E.field := by
  letI : Algebra.IsQuadraticExtension F.Carrier E.field := { finrank_eq_two' := s.degree }
  exact galoisRestriction F E s.w⁻¹

theorem fieldAction_ne_one : s.fieldAction ≠ 1 := by
  let : Algebra.IsQuadraticExtension F.Carrier E.field := { finrank_eq_two' := s.degree }
  intro h
  exact s.outside ((weilSubgroup F E).inv_mem_iff.mp
    ((galoisRestriction_eq_one_iff F E s.w⁻¹).mp h))

theorem fieldAction_eq (t : QuadraticWeilLift F E) : t.fieldAction = s.fieldAction := by
  let : Algebra.IsQuadraticExtension F.Carrier E.field := { finrank_eq_two' := s.degree }
  obtain ⟨a,rfl⟩ := s.exists_translate t
  change galoisRestriction F E (s.w * a.val)⁻¹ = galoisRestriction F E s.w⁻¹
  rw [mul_inv_rev, map_mul, map_inv, (galoisRestriction_eq_one_iff F E a.val).mpr a.property,
    inv_one, one_mul]

theorem fieldAction_sq : s.fieldAction ^ 2 = 1 := by
  let : Algebra.IsQuadraticExtension F.Carrier E.field := { finrank_eq_two' := s.degree }
  change (galoisRestriction F E s.w⁻¹) ^ 2 = 1
  rw [← map_pow, galoisRestriction_eq_one_iff]
  exact Subgroup.sq_mem_of_index_two s.index _

theorem reciprocity_action (e : ReciprocityFamily F) (he : NormalizedReciprocity F e)
    (w : weilSubgroup F E) :
    reciprocityUnits F e E (s.action w) =
      Units.map s.fieldAction.toMonoidHom (reciprocityUnits F e E w) := by
  let : CharZero F.Carrier := Algebra.charZero_of_charZero (Padic p) F.Carrier
  let : Algebra.IsQuadraticExtension F.Carrier E.field := { finrank_eq_two' := s.degree }
  have h : s.action w = conjugateWeil F E s.w⁻¹ w := by
    apply Subtype.ext
    rw [s.action_val, conjugateWeil_val, inv_inv]
  rw [h]
  exact reciprocityUnits_conjugateWeil F E e he s.w⁻¹ w

end Parameter.QuadraticWeilLift

namespace ECR.WeilPullback
variable {C : Catalog.{u,v,w}} (e : ReciprocityFamily F) (he : NormalizedReciprocity F e)
    (t : E.fieldˣ ≃* C.U)
    (ht : ∀ z, t (Units.map s.fieldAction.toMonoidHom z) = C.conjugate (t z))
    (hc : ∀ η, C.character η → letI := (fieldData F E).topology; Continuous (η.comp t.toMonoidHom))

/-- The character pullback for a catalog with the field units and their conjugation
identified, using the given normalized common-closure family. -/
def ofReciprocity : WeilPullback C s := by
  letI := (fieldData F E).topology
  refine ⟨t.toMonoidHom.comp (reciprocityUnits F e E).toMonoidHom, ?_, ?_⟩
  · intro w
    change t (reciprocityUnits F e E (s.action w)) = C.conjugate (t (reciprocityUnits F e E w))
    rw [s.reciprocity_action e he, ht]
  · intro η hη
    exact (hc η hη).comp (reciprocityUnits F e E).continuous

theorem ofReciprocity_character (η : C.U →* ℂˣ) (hη : C.character η) :
    (ofReciprocity s e he t ht hc).character η hη =
      weilCharacter F e E (by letI := (fieldData F E).topology; exact ⟨η.comp t.toMonoidHom, hc η hη⟩) := by
  ext w
  rfl

end ECR.WeilPullback
end Langlands.Endoscopy
