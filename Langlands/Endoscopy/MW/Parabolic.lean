import Langlands.Endoscopy.SimultaneousTransfer.AlgebraicOrbit
import Langlands.GroupScheme.Rational.LeviSubgroup
import Langlands.GroupScheme.Rational.TorusNormalizer

/-! # Parabolic and Levi spaces in the chart of a rational point -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

universe u

namespace Langlands.Endoscopy.MW
open SimultaneousTransfer

variable {F : Type u} [Field F] {G H : GroupScheme (Spec (CommRingCat.of F))}

/-- The normalizer in the component `G θ`. Test after every further pullback. -/
def twistedNormalizer (θ : G ≅ G) (D : SubgroupFunctor G)
    (T : Over (Spec (CommRingCat.of F))) : Set (T ⟶ G.X) :=
  {z | ∀ (U : Over (Spec (CommRingCat.of F))) (a : U ⟶ T) (x : U ⟶ G.X),
    (a ≫ z) * (x ≫ θ.hom.hom.hom) * (a ≫ z)⁻¹ ∈ D.carrier U ↔ x ∈ D.carrier U}

/-- An ordinary parabolic pair defined over the ground field. -/
structure ParabolicPair (G : GroupScheme (Spec (CommRingCat.of F))) where
  reductive : IsConnectedReductive G
  P : GroupScheme (Spec (CommRingCat.of F))
  M : GroupScheme (Spec (CommRingCat.of F))
  i : P ⟶ G
  l : M ⟶ P
  parabolic : IsParabolicSubgroup i
  levi : IsRationalLeviSubgroup l

namespace ParabolicPair
variable (A : ParabolicPair G)

abbrev m : A.M ⟶ G := A.l ≫ A.i

/-- The parabolic normalizer, possibly empty. -/
def parabolicPoints (θ : G ≅ G) (T : Over (Spec (CommRingCat.of F))) : Set (T ⟶ G.X) :=
  twistedNormalizer θ (SubgroupFunctor.range A.i) T

/-- The simultaneous normalizer depends on the choice of parabolic as well as the Levi. -/
def leviPoints (θ : G ≅ G) (T : Over (Spec (CommRingCat.of F))) : Set (T ⟶ G.X) :=
  A.parabolicPoints θ T ∩ twistedNormalizer θ (SubgroupFunctor.range A.m) T

/-- A rational origin with the restricted scheme automorphisms. -/
structure Origin (θ : G ≅ G) where
  z : rationalPoints G
  actP : A.P ≅ A.P
  actM : A.M ≅ A.M
  restrictP : actP.hom ≫ A.i = A.i ≫ (adjointAt θ z).hom
  restrictM : actM.hom ≫ A.l = A.l ≫ actP.hom

end ParabolicPair

/-- A presentation of an `F`-Levi space with a rational chart. The underlying
subspace is given by `ParabolicPair.leviPoints` independently of this chart. -/
structure LeviSpace (θ : G ≅ G) extends ParabolicPair G where
  origin : toParabolicPair.Origin θ

/-- Left coordinates of the inclusion with origin `z`. -/
def translateInclusion (i : H ⟶ G) (z : rationalPoints G)
    {T : Over (Spec (CommRingCat.of F))} (x : T ⟶ H.X) : T ⟶ G.X :=
  (x ≫ i.hom.hom) * G.constantPoint z T

/-- The translate identifies the scheme with the subspace on every test,
naturally and equivariantly for both actions. -/
def IsSpaceChart (θ : G ≅ G) (β : H ≅ H) (i : H ⟶ G) (z : rationalPoints G)
    (X : ∀ T : Over (Spec (CommRingCat.of F)), Set (T ⟶ G.X)) : Prop :=
  (∀ (T : Over (Spec (CommRingCat.of F))) (p : T ⟶ G.X),
    p ∈ X T ↔ ∃! x : T ⟶ H.X, translateInclusion i z x = p) ∧
  (∀ {T U : Over (Spec (CommRingCat.of F))} (a : U ⟶ T) (x : T ⟶ H.X),
    translateInclusion i z (a ≫ x) = a ≫ translateInclusion i z x) ∧
  ∀ (T : Over (Spec (CommRingCat.of F))) (g x h : T ⟶ H.X),
    translateInclusion i z (g * x * (h ≫ β.hom.hom.hom)) =
      (g ≫ i.hom.hom) * translateInclusion i z x * ((h ≫ i.hom.hom) ≫ θ.hom.hom.hom)

/-- Construction of both spaces from nonemptiness of the rational parabolic
normalizer, with arbitrary origins, and the ordinary specialization. -/
def ParabolicSpacesStatement : Prop :=
  ∀ {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (A : ParabolicPair G) (θ : G ≅ G),
    ((A.parabolicPoints θ (Over.mk (𝟙 _))).Nonempty → Nonempty (A.Origin θ)) ∧
    (∀ z : rationalPoints G, z ∈ A.leviPoints θ (Over.mk (𝟙 _)) ↔
      ∃ o : A.Origin θ, o.z = z) ∧
    (∀ o : A.Origin θ,
      IsSpaceChart θ o.actP A.i o.z (A.parabolicPoints θ) ∧
      IsSpaceChart θ o.actM A.m o.z (A.leviPoints θ)) ∧
    ∀ T : Over (Spec (CommRingCat.of F)),
      A.parabolicPoints (Iso.refl G) T = (SubgroupFunctor.range A.i).carrier T ∧
      A.leviPoints (Iso.refl G) T = (SubgroupFunctor.range A.m).carrier T

end Langlands.Endoscopy.MW
