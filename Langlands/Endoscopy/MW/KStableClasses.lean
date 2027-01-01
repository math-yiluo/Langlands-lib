import Langlands.Endoscopy.MW.KRegularStable

/-! # Rational classes in a stable class of a real twisted K-space -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.MW

namespace KSpace
variable (K : KSpace) (p : K.points) (i : K.family.Index)

/-- The double quotient of the corrected set of conjugators in component `i`. -/
abbrev DoubleClasses := Quot (fun y z : K.Y p i => K.SameDouble p i y.val z.val)

/-- The portion of the stable class lying in component `i`. -/
abbrev StablePart := {x : (K.family.component i).points // K.Stable p ⟨i, x⟩}

/-- Conjugacy classes under the real points of the target group. -/
abbrev RationalClasses := Quot (fun x z : K.StablePart p i =>
  (K.space i).IsConjugate ⊤ x.val z.val)

/-- The class map takes a conjugator to the orbit of its descended value. -/
def ClassFormula (f : ∀ j, K.DoubleClasses p j → K.RationalClasses p j) : Prop :=
  ∀ j (y : K.Y p j) (x : K.StablePart p j),
    (K.family.component j).G.constantPoint x.val _ = K.atConjugator p j y.val →
      f j (Quot.mk _ y) = Quot.mk _ x

end KSpace

/-- The map on tagged double cosets surjects onto the rational classes in a
stable class. For a strongly regular point of a K-triplet it is bijective. -/
def KStableClassesStatement : Prop :=
  (∀ (K : KSpace) (p : K.points), ∃! f, K.ClassFormula p f) ∧
  (∀ (K : KSpace) (p : K.points) (f : ∀ i, K.DoubleClasses p i → K.RationalClasses p i),
    K.ClassFormula p f → Function.Surjective (Sigma.map id f)) ∧
  ∀ (A : KTriplet) (p : A.space.points), A.space.StronglyRegular p →
    ∀ f, A.space.ClassFormula p f → Function.Bijective (Sigma.map id f)

end Langlands.Endoscopy.MW
