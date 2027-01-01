import Langlands.Endoscopy.MW.LocalCharacters
import Langlands.Endoscopy.MW.KTripletProof

/-! # Component characters of a real twisted K-triplet -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.MW
attribute [local instance] componentAffine componentFiniteType geometricAffine

namespace KTriplet
variable (A : KTriplet)

/-- The character of a component obtained by transport to a geometric pinning. -/
def componentCharacter (L : TorusLaw realWeilProjection) (j : A.space.family.Index) :
    (A.space.family.component j).points →* ℂˣ :=
  let h := (A.space.family.component j).reductive
  let q := geometricPinning h
  L.pinned h q (A.space.classTransport A.i j A.p q A.T.a)

/-- The component character for the normalized real torus correspondence. -/
def omega (j : A.space.family.Index) : (A.space.family.component j).points →* ℂˣ :=
  A.componentCharacter TorusLLC.realTorusLaw j

/-- Present the same K-space with the indicated triplet as its starting component. -/
def withComponent (j : A.space.family.Index) (q : ComponentPin (A.space.family.component j))
    (T : RealTriplet q) (h : T.θ = A.space.θ j) : KTriplet := ⟨A.space, j, q, T, h⟩

end KTriplet

/-- The component characters are continuous and can be computed in every
pinning. Transporting the starting class to another component and using that
component as origin leaves every character unchanged. -/
def KCharactersStatement : Prop :=
  ∀ (A : KTriplet) (L : TorusLaw realWeilProjection),
    A.componentCharacter L A.i = A.T.character L ∧
    (∀ j, PointContinuous (A.space.family.component j).reductive (A.componentCharacter L j)) ∧
    ∀ E, A.space.TransportsClasses E → ∀ j (q : ComponentPin (A.space.family.component j)),
      A.componentCharacter L j = L.pinned (A.space.family.component j).reductive q
        (E A.i j A.p q A.T.a) ∧
      ∀ (T : RealTriplet q) (h : T.θ = A.space.θ j), T.a = E A.i j A.p q A.T.a →
        T.character L = A.componentCharacter L j ∧
        ∀ k, (A.withComponent j q T h).componentCharacter L k = A.componentCharacter L k

end Langlands.Endoscopy.MW
