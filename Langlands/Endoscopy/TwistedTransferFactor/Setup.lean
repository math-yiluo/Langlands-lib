import Langlands.Endoscopy.SimultaneousTransfer.GeometricNorm

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TwistedTransferFactor
open Langlands.GroupScheme SimultaneousTransfer

universe u
variable {K : Type u} [Field K] {G : GroupScheme (Spec (CommRingCat.of K))}

/-- KS §1.1 over the geometric field, applied to the automorphism `Int(p) θ`. -/
def PreservesPair (θ : G ≅ G) (p : rationalPoints G) : Prop :=
  ∃ (B : GroupScheme (Spec (CommRingCat.of K)))
    (T : CommGroupScheme (Spec (CommRingCat.of K))) (i : B ⟶ G) (j : T.toGrp ⟶ G),
    IsBorelPair i j ∧ ∃ (b : B ≅ B) (t : T.toGrp ≅ T.toGrp),
      i ≫ (adjointAt θ p).hom = b.hom ≫ i ∧ j ≫ (adjointAt θ p).hom = t.hom ≫ j

/-- KS §3.3 over the geometric field. The stabilizer includes every component. -/
def GeometricallyStrong (θ : G ≅ G) (p : rationalPoints G) : Prop :=
  PreservesPair θ p ∧ IsMulCommutative ((rationalTwist θ).centralizer p)

/-- KS strong θ-regularity of a rational point, tested over the algebraic closure. -/
def StronglyRegular (θ : G ≅ G) (p : rationalPoints G) : Prop :=
  let b := toAlgebraicClosure K
  TwistedSemisimple θ p ∧ IsMulCommutative
    ((rationalTwist ((GroupScheme.baseChange b).mapIso θ)).centralizer (baseChangeBasePoint b G p))

/-- KS Lemma 3.2.A(1) in coordinates at a pinned origin `e`, with the strong locus. -/
def TorusReductionStatement : Prop :=
  ∀ {K : Type u} [Field K] [CharZero K] [IsAlgClosed K]
    (G : GroupScheme (Spec (CommRingCat.of K))) [IsAffineHom G.X.hom]
    (θ : G ≅ G) (P : SplitPinning G) (e : rationalPoints G) (a : P.Iso P),
    a.groupIso = adjointAt θ e →
    (∃ (B : GroupScheme (Spec (CommRingCat.of K))) (i : B ⟶ G) (b : B ≅ B),
      IsBorelPair i P.inclusion ∧ i ≫ a.groupIso.hom = b.hom ≫ i) ∧
    ∀ p : rationalPoints G,
      (PreservesPair θ p ↔ ∃ t x,
        (rationalTwist θ).conj x (rationalPoints.map P.inclusion t * e) = p) ∧
      (GeometricallyStrong θ p ↔ ∃ t x,
        (rationalTwist θ).conj x (rationalPoints.map P.inclusion t * e) = p ∧
        IsMulCommutative ((rationalTwist θ).centralizer (rationalPoints.map P.inclusion t * e)))

end Langlands.Endoscopy.TwistedTransferFactor
