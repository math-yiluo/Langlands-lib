import Langlands.Endoscopy.GenericIntertwining.ShahidiCoefficient
import Langlands.Endoscopy.GenericIntertwining.RestrictionGamma
import Langlands.LocalFactor.Inductive.SystemInductionCorrectionProof

/-! # The sign of the change of character for inversion fields -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open Filter HarmonicAnalysis Langlands.LocalFactor Langlands.LocalFactor.CommonClosure
open Langlands.LocalFactor.CommonClosureSpectral Langlands.LocalFactor.NonabelianSystem VirtualRepresentation
open scoped Topology

universe u v

/-- In either kind of rank-one cover, retain the field over which the
simply connected group of absolute type A₁ or A₂ is defined. -/
def RankOneFields.baseField {κ : Type u} : RankOneFields κ → κ
  | .sl k => k
  | .su k _ => k

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (E : Extension F)

/-- Intermediates over the working ground field in a common closure. -/
abbrev InversionField := {L : Extension F // E.field ≤ L.field}

namespace InversionField

variable (e : ReciprocityFamily F) (ε : Assignment.{u,v} F) (hε : IsSystem F e ε)
  (ψ : AdditiveCharacter F E) (μ : SelfDualMeasure F E ψ)
  (ν : ∀ k : InversionField F E, SelfDualMeasure F k.val
    (traceCharacter F E k.val k.property ψ))
  (w : weilSubgroup F E) (hw : reciprocityUnits F e E w = -1)

/-- Evaluate an entire family of constants with one ground character. -/
def constants (k : InversionField F E) : ℂˣ :=
  extensionLambda F e ε hε E k.val k.property ψ μ (ν k)

def conjugate (k : InversionField F E) : ℂˣ :=
  extensionLambda F e ε hε E k.val k.property (oppositeCharacter F E ψ)
    (oppositeMeasure F E ψ μ) (oppositeTraceMeasure F E k.val k.property ψ (ν k))

/-- Determinant of the induced trivial line on the chosen Weil lift. -/
def sign (k : InversionField F E) : ℂˣ :=
  GradedPair.sign.{u,v} F E k.val k.property w

include hw in
theorem conjugate_eq (k : InversionField F E) :
    conjugate F E e ε hε ψ μ ν k = sign.{u,v} F E w k * constants F E e ε hε ψ μ ν k :=
  extensionLambda.opposite F e ε hε E k.val k.property ψ μ (ν k)
    (Inductive.systemInductionCorrection F) w hw

include hw hε μ in
/-- Scaling twice by minus one recovers the original epsilon value. -/
theorem sign_sq (k : InversionField F E) : (sign.{u,v} F E w k) ^ 2 = 1 := by
  have hop : oppositeCharacter F E (oppositeCharacter F E ψ) = ψ := by
    let := (fieldData F E).topology
    apply UnitaryAdditiveCharacter.ext
    intro a
    rw [oppositeCharacter_apply, oppositeCharacter_apply, neg_neg]
  let V := induce F E k.val k.property (trivialLine.{u,v} F k.val)
  have hc := epsilon_neg F e ε hε E (oppositeCharacter F E ψ) μ.val w hw V
  rw [hop, epsilon_neg F e ε hε E ψ μ.val w hw V, ← mul_assoc] at hc
  rw [sq]
  exact mul_right_cancel (hc.symm.trans (one_mul _).symm)

/-- Product of the determinant signs for the base fields, counting roots
with multiplicity and ignoring the quadratic top fields. -/
def baseSign (x : ArthurLine (InversionField F E)) : ℂˣ :=
  (x.roots.map (fun r => sign.{u,v} F E w r.baseField)).prod

include hw hε μ in
theorem weyl_sign (x : ArthurLine (InversionField F E)) :
    x.weyl (sign.{u,v} F E w) = baseSign.{u,v} F E w x := by
  unfold ArthurLine.weyl baseSign
  congr 1
  apply List.map_congr_left
  intro r _
  cases r with
  | sl k => rfl
  | su k t =>
    rw [RankOneFields.factor, RankOneFields.baseField,
      sign_sq F E e ε hε ψ μ w hw t, one_mul]
    exact inv_eq_of_mul_eq_one_right (by rw [← sq, sign_sq F E e ε hε ψ μ w hw k])

include hw in
theorem weyl_conjugate (x : ArthurLine (InversionField F E)) :
    x.weyl (conjugate F E e ε hε ψ μ ν) =
      baseSign.{u,v} F E w x * x.weyl (constants F E e ε hε ψ μ ν) := by
  rw [x.weyl_mul (conjugate_eq F E e ε hε ψ μ ν w hw),
    weyl_sign F E e ε hε ψ μ w hw x]

include hw hε ν μ in
theorem baseSign_independent (x : ArthurLine (InversionField F E))
    (w' : weilSubgroup F E) (hw' : reciprocityUnits F e E w' = -1) :
    baseSign.{u,v} F E w x = baseSign.{u,v} F E w' x :=
  mul_right_cancel ((weyl_conjugate F E e ε hε ψ μ ν w hw x).symm.trans
    (weyl_conjugate F E e ε hε ψ μ ν w' hw' x))

include hw in
/-- The nonarchimedean obstruction to (S2′), after (S1′) has been supplied
at the Shahidi representative with the conjugate gamma list. -/
theorem mixed_iff (x : ArthurLine (InversionField F E))
    {g : List ShahidiGrade} {d s : ℂ} {A B : ℂ → ℂ}
    (hA : ∃ᶠ z in 𝓝[≠] s, A z ≠ 0)
    (h₁ : LocalCoefficientGerm (x.shahidi (conjugate F E e ε hε ψ μ ν) g d) A B s) :
    LocalCoefficientGerm (x.shahidi (constants F E e ε hε ψ μ ν) g d) A B s ↔
      baseSign.{u,v} F E w x = 1 := by
  rw [x.mixed_iff (conjugate_eq F E e ε hε ψ μ ν w hw) hA h₁,
    weyl_sign F E e ε hε ψ μ w hw x]

end InversionField

end Langlands.Endoscopy.GenericIntertwining
