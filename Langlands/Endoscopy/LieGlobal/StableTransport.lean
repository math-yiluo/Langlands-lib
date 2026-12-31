import Langlands.Endoscopy.LieKernel.Comparison
import Langlands.GroupScheme.GaloisPointRational

/-! # Rational transport between commutative Lie centralizers -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.LieGlobal

open GroupScheme GaloisPointComparison Weighted

universe u

/-- The isomorphism of centralizers restricts every conjugator between the
two vectors over the extension field. -/
def TransportsLie {k : Type u} [Field k] (K : Type u) [Field K] [Algebra k K]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    {T U : CommGroupScheme (Spec (CommRingCat.of k))}
    (X Y : Additive (lieKernel G k)) (i : T.toGrp ⟶ G) (j : U.toGrp ⟶ G)
    (e : T.toGrp ≅ U.toGrp) : Prop :=
  let B := GroupScheme.baseChange (algebraBaseMap k K)
  ∀ g : rationalPoints (baseChanged k K G),
    adjoint G K (baseChangeCoeffEquiv k K G g) (GeometricLie.extend K G X).val =
      (GeometricLie.extend K G Y).val →
    B.map e.hom ≫ B.map j = B.map i ≫ ((baseChanged k K G).innerIso g).hom

/-- Conjugacy over a Galois extension canonically identifies the full
commutative centralizers over the base field and preserves ambient characters. -/
def StableTransportStatement : Prop :=
  ∀ {k : Type u} [Field k] (K : Type u) [Field K] [Algebra k K] [IsGalois k K]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] {T U : CommGroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom T.toGrp.X.hom] [IsAffineHom U.toGrp.X.hom]
    (X Y : Additive (lieKernel G k)) (i : T.toGrp ⟶ G) (j : U.toGrp ⟶ G),
    (Lie.elementCentralizer G X.toMul).IsRepresentedBy i →
    (Lie.elementCentralizer G Y.toMul).IsRepresentedBy j →
    Y ∈ LieKernel.stable G K X →
    (∃! e, TransportsLie K X Y i j e) ∧
    ∀ e, TransportsLie K X Y i j e →
      ∀ (A : CommGroupScheme (Spec (CommRingCat.of k))) (χ : G ⟶ A.toGrp),
        e.hom ≫ j ≫ χ = i ≫ χ

end Langlands.Endoscopy.LieGlobal
