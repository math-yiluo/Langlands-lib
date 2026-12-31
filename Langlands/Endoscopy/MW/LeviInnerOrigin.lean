import Langlands.Endoscopy.MW.Parabolic

/-! # Restriction of an ambient twist induced geometrically by a Levi point -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

universe u

namespace Langlands.Endoscopy.MW

/-- If the two twists become conjugation by the same Levi point after a
field extension, the identity is a rational origin of the simultaneous
normalizer and the given Levi twist is its restricted automorphism. -/
def LeviInnerOriginStatement : Prop :=
  ∀ {F K : Type u} [Field F] [Field K] [Algebra F K]
    {H : GroupScheme (Spec (CommRingCat.of F))}
    (A : ParabolicPair H) (θ : H ≅ H) (β : A.M ≅ A.M),
    let B := GroupScheme.baseChange (Spec.map (CommRingCat.ofHom (algebraMap F K)))
    ∀ g : rationalPoints (B.obj A.M),
      B.mapIso β = (B.obj A.M).innerIso g →
      B.mapIso θ = (B.obj H).innerIso (rationalPoints.map (B.map A.m) g) →
      ∃ o : A.Origin θ, o.z = 1 ∧ o.actM = β ∧
        IsSpaceChart θ o.actP A.i 1 (A.parabolicPoints θ) ∧
        IsSpaceChart θ β A.m 1 (A.leviPoints θ)

end Langlands.Endoscopy.MW
