import Langlands.GroupScheme.Rational.TorusWeylGaloisAction
import Langlands.GroupScheme.HomConjugacy

/-! # Finite transporter labels for geometric torus identifications -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open scoped _root_.CategoryTheory.MonObj
universe u

/-- Given a fixed map into a connected reductive group over the algebraic closure,
there are only finitely many ways to identify its source with a given maximal torus
so that the resulting embedding is conjugate to the fixed map. -/
def GeometricTransportersStatement : Prop :=
  ∀ {F K : Type u} [Field F] [Field K] [Algebra F K] [IsAlgClosure F K]
    {G : GroupScheme (Spec (CommRingCat.of F))} {T : CommGroupScheme (Spec (CommRingCat.of F))}
    (i : T.toGrp ⟶ G) (A : CommGroupScheme (Spec (CommRingCat.of K)))
    (f : A.toGrp ⟶ (GroupScheme.baseChange (algebraBaseMap F K)).obj G),
    IsConnectedReductive G → IsMaximalTorus i →
    Set.Finite {e : A ≅ (CommGroupScheme.baseChange (algebraBaseMap F K)).obj T |
      HomConjugate f (CommGroupScheme.groupHom e.hom ≫ (GroupScheme.baseChange (algebraBaseMap F K)).map i)}

end Langlands.Endoscopy.Generic
