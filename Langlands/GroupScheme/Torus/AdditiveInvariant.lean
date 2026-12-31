import Langlands.GroupScheme.Rational.CharacterGaloisAction
import Langlands.GroupScheme.Rational.RootSubgroupStructureStatement

/-! # Additive invariants of tori and finite kernels -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

universe u

/-- An invariant of tori additive on short exact sequences and valued in a
rational vector space also gives the difference for a map with finite kernel,
using the character lattice of the quotient by the image. -/
def TorusAdditiveInvariantStatement : Prop :=
  ∀ {F : Type u} [Field F] [CharZero F] {V : Type u} [AddCommGroup V] [Module ℚ V]
    (w : CommGroupScheme (Spec (CommRingCat.of F)) → V),
    (∀ {K B H : CommGroupScheme (Spec (CommRingCat.of F))}
      (i : K.toGrp ⟶ B.toGrp) (p : B.toGrp ⟶ H.toGrp),
      IsTorus K.toGrp → IsTorus B.toGrp → IsTorus H.toGrp → IsClosedSubgroup i →
      RelativeRoot.IsFppfQuotient (SubgroupFunctor.range i) p → w B = w K + w H) →
    ∀ {Z T U : CommGroupScheme (Spec (CommRingCat.of F))} (g : Z.toGrp ⟶ T.toGrp),
      IsTorus Z.toGrp → IsTorus T.toGrp → IsTorus U.toGrp → IsFinite (kernel g).X.hom →
      let L := GroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))
      ∀ e : rationalCharacters (L.obj U.toGrp) →+ rationalCharacters (L.obj T.toGrp),
        Function.Injective e → e.range = (characterRestrict (L.map g)).ker →
        (∀ (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) χ,
          e (rationalCharacters.galoisRepresentation F (AlgebraicClosure F) U.toGrp σ χ) =
            rationalCharacters.galoisRepresentation F (AlgebraicClosure F) T.toGrp σ (e χ)) →
        w T = w Z + w U

end Langlands.GroupScheme
