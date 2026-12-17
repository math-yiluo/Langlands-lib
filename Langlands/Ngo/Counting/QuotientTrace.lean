import Langlands.Ngo.Counting.QuotientTwists
import Langlands.Ngo.Counting.PointCharacter
import Langlands.Ngo.Counting.SchemeTrace

/-! # Weighted trace for rational objects of the quotient -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo.Counting

open Langlands.GroupScheme GaloisPoint PresheafTorsor
open Langlands.GroupoidCardinality Langlands.ProfiniteCohomology

universe u v

variable (k : Type u) [Field k] (G : CommGroupScheme (Spec (.of k)))
  [IsSmoothRep (pointModule k G)] {X : Over (Spec (.of k))} [SchemeAction G.toGrp X]

/-- The class of a rational quotient object computed in any geometric section. -/
def IsTorsorClass (cl : Weight (QuotientObject G.toGrp X) (pointH1 k G)) : Prop :=
  ∀ A, Nonempty (GeoSection k G A) ∧
    ∀ x : GeoSection k G A, ∃ z : pointCocycles k G,
      (∀ g, cocycleValue k G z g = sectionTwist k G A x g) ∧ cl.val A = pointClass k G z

/-- Evaluate a character of continuous cohomology on quotient classes. -/
def torsorWeight {K : Type v} [Field K]
    (cl : Weight (QuotientObject G.toGrp X) (pointH1 k G)) (κ : pointH1 k G →* Kˣ) :
    Weight (QuotientObject G.toGrp X) K where
  val A := κ (cl.val A)
  invariant f := by rw [cl.invariant f]

/-- The character-weighted trace formula for the quotient groupoid over a finite field. -/
def QuotientTraceStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (k : Type u) [Field k] [Finite k]
    [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)]
    [Fact (ringChar (AlgebraicClosure k)).Prime] [Fact (ringChar (AlgebraicClosure k) ≠ ℓ)]
    (G : CommGroupScheme (Spec (.of k))) [LocallyOfFiniteType G.X.hom] [QuasiCompact G.X.hom]
    (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    [IsSeparated X.hom] [a : SchemeAction G.toGrp X],
    let c := componentProjection k G
    let H := finiteTypeIdentityComponent G.toGrp
    ∃ (h : GroupoidCardinality.IsFinite (QuotientObject G.toGrp X))
      (hs : IsSmoothRep (pointModule k G)),
      letI := hs
      ∃ cl : Weight (QuotientObject G.toGrp X) (pointH1 k G),
        IsTorsorClass k G cl ∧
        ∀ κ : pointH1 k G →* (PadicAlgCl ℓ)ˣ,
          ∃ χ : componentGroup k G →* (PadicAlgCl ℓ)ˣ, IsComponentLift k G κ χ ∧
            ∃ F : CharacterOperators ℓ k G a (χ.comp c),
              IsCharacterFrobenius ℓ k G a (χ.comp c) F ∧
              (Nat.card (affinePoints H (CommAlgCat.of k k)) : PadicAlgCl ℓ) *
                weightedCard h (torsorWeight k G cl κ) = characterTrace ℓ k G a (χ.comp c) F

end Langlands.Ngo.Counting
