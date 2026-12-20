import Langlands.Endoscopy.Classical.ReflectionRoots
import Langlands.Endoscopy.CoTempered.DiagramNormalization
import Langlands.LocalFactor.CommonClosureInductionTwist
import Langlands.LocalFactor.CommonClosureCoherence

/-! # Root fields for the two-grade normalization -/

noncomputable section
namespace Langlands.Endoscopy.ClassicalReflection
open CoTempered.MainDiagram GenericIntertwining
open Langlands.LocalFactor CommonClosure CommonClosureSpectral NonabelianSystem.DeligneHenniart
open Langlands.Endoscopy.LocalFactor

universe u
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p}
  {ψ : AdditiveCharacter F (baseExtension F)}
  (μ : SelfDualMeasure F (baseExtension F) ψ)

/-- The base entry uses the original measure, with the identity trace. -/
def baseRoot : RootField ψ where
  K := baseExtension F
  measure := (traceCharacter_self F (baseExtension F) ψ).symm ▸ μ

private theorem same_constant {χ : AdditiveCharacter F (baseExtension F)} (e : χ = ψ) :
    let z := Parameter.normalizedSystem.{u,u} F
    conditionalLanglandsConstant F z.val.1 z.val.2 z.property (baseExtension F) χ
      (e.symm ▸ μ) (trivialLine F (baseExtension F)) =
    conditionalLanglandsConstant F z.val.1 z.val.2 z.property (baseExtension F) ψ μ
      (trivialLine F (baseExtension F)) := by
  subst χ
  rfl

theorem fieldLambda_base : fieldLambda μ (baseRoot μ).measure = 1 := by
  unfold fieldLambda extensionLambda
  dsimp only [baseRoot]
  have e := same_constant μ (traceCharacter_self F (baseExtension F) ψ)
  dsimp only at e
  rw [CommonClosure.induce_self.{u,u} F (baseExtension F) bot_le, e]
  exact mul_inv_cancel _

variable {f : Family} {k r : ℕ}

/-- Field of the diagram action. Only the outer forms require a quadratic extension. -/
structure Splitting (f : Family) (ψ : AdditiveCharacter F (baseExtension F)) where
  field : RootField ψ
  degree : (f = .outerD ∨ f.unitary = true) → Module.finrank F.Carrier field.K.field = 2

namespace Splitting
variable (D : Splitting f ψ)

def sl : Diagram → List (RootField ψ)
  | .fixed => [baseRoot μ]
  | .exchanged => [D.field]
  | .linked => []

def su : Diagram → List (RootField ψ × RootField ψ)
  | .linked => [(baseRoot μ,D.field)]
  | _ => []

variable (S : Set (Internal f k r))

theorem outer_of_linked (a : Inversions S) (h : inversionType S a = .linked) : f = .oddU := by
  rw [inversionType, diagram_eq] at h
  generalize (inversionsEquiv S).symm a = b at h
  rcases b with (t | t | t) <;> cases f <;> simp_all [table,pairType,axisType,Family.unitary]

/-- Use a common order on the transverse roots for all residual refinements. -/
def enumerate : List (Inversions S) :=
  (Finset.univ : Finset (Transverse f k r)).toList.map (inversionsEquiv S)

theorem enumerate_nodup : (enumerate S).Nodup :=
  (Finset.nodup_toList _).map (inversionsEquiv S).injective

theorem mem_enumerate (a : Inversions S) : a ∈ enumerate S := by
  exact List.mem_map.mpr ⟨_, Finset.mem_toList.mpr (Finset.mem_univ _),
    (inversionsEquiv S).apply_symm_apply a⟩

/-- Each inverted reduced root contributes exactly one entry to the appropriate list. -/
def fields : InversionFields ψ where
  sl := (enumerate S).flatMap fun a => D.sl μ (inversionType S a)
  su := (enumerate S).flatMap fun a => D.su μ (inversionType S a)
  quadratic := by
    intro x hx
    obtain ⟨a,_,ha⟩ := List.mem_flatMap.mp hx
    cases h : inversionType S a <;> simp [h,su] at ha
    subst x
    have he := outer_of_linked S a h
    have hd := D.degree (Or.inr (by rw [he]; rfl))
    refine ⟨bot_le, ?_⟩
    change Module.finrank F.Carrier D.field.K.field = 2 * Module.finrank F.Carrier (⊥ :
      IntermediateField F.Carrier (AlgebraicClosure F.Carrier))
    rw [hd, IntermediateField.finrank_bot, mul_one]

theorem fields_refine (T : Set (Internal f k r)) : D.fields μ S = D.fields μ T := by
  simp [fields, enumerate, List.flatMap_map, inversionType]

private theorem list_product (l : List (Inversions S)) :
    ((l.flatMap (fun a => D.sl μ (inversionType S a))).map fun x => fieldLambda μ x.measure).prod *
    ((l.flatMap (fun a => D.su μ (inversionType S a))).map fun x =>
       fieldLambda μ x.2.measure ^ 2 * (fieldLambda μ x.1.measure)⁻¹).prod =
    (l.map fun a => rankOne (fieldLambda μ (baseRoot μ).measure) (fieldLambda μ D.field.measure)
      (inversionType S a)).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, ← ih]
    cases h : inversionType S a <;>
      simp only [List.flatMap_cons, h, sl, su, List.map_append, List.prod_append, List.map_cons,
        List.map_nil, List.prod_cons, List.prod_nil, one_mul, mul_one, rankOne] <;> ac_rfl

theorem weylLambda_fields : weylLambda μ (D.fields μ S) = weyl S 1 (fieldLambda μ D.field.measure) := by
  unfold weylLambda fields weyl
  dsimp only
  rw [list_product, enumerate, List.map_map, Finset.prod_map_toList, fieldLambda_base, prod_inversions]
  simp [Function.comp_def, inversionType]

theorem weylLambda_count : weylLambda μ (D.fields μ S) = fieldLambda μ D.field.measure ^ exponent f k r := by
  rw [weylLambda_fields, weyl_eq]

theorem weylLambda_refine (T : Set (Internal f k r)) :
    weylLambda μ (D.fields μ S) = weylLambda μ (D.fields μ T) := by
  rw [weylLambda_count, weylLambda_count]

end Splitting
end Langlands.Endoscopy.ClassicalReflection
