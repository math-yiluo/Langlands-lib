import Langlands.Endoscopy.MW.WeylParameters
import Langlands.Endoscopy.SimultaneousTransfer.Source
import Langlands.GroupScheme.Dynamic.Basic
import Langlands.GroupScheme.Rational.TorusCentralizer

/-! # Levi spaces as twisted centralizers of their split centers -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

universe u

namespace Langlands.Endoscopy.MW
open SimultaneousTransfer

/-- The points in the twisted chart whose adjoint action fixes the given
torus pointwise, including after every further pullback. -/
def twistedCentralizer {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (θ : G ≅ G) {T : CommGroupScheme (Spec (CommRingCat.of F))} (i : T.toGrp ⟶ G)
    (U : Over (Spec (CommRingCat.of F))) : Set (U ⟶ G.X) :=
  {z | ∀ (V : Over (Spec (CommRingCat.of F))) (a : V ⟶ U) (x : V ⟶ T.X),
    (a ≫ z) * ((x ≫ i.hom.hom) ≫ θ.hom.hom.hom) * (a ≫ z)⁻¹ = x ≫ i.hom.hom}

/-- A fixed cocharacter recovers the given pair. The ordinary and twisted
centralizers of the fixed split center recover the Levi and the Levi space. -/
def LeviCentralizerStatement : Prop :=
  ∀ {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
    {θ : G ≅ G}, FiniteGeometricOuterOrder θ → ∀ A : LeviSpace θ,
      FiniteGeometricOuterOrder A.origin.actM ∧
      ∀ C : A.Center,
        (∃ ν : cocharacterLattice C.torus,
          (Dynamic.parabolic (CommGroupScheme.groupHom ν ≫ A.inclusion C)).IsRepresentedBy A.i ∧
          Dynamic.centralizer (CommGroupScheme.groupHom ν ≫ A.inclusion C) =
            SubgroupFunctor.range A.m) ∧
        torusCentralizer (A.inclusion C) = SubgroupFunctor.range A.m ∧
        ∀ U : Over (Spec (CommRingCat.of F)),
          twistedCentralizer θ (A.inclusion C) U = A.leviPoints θ U

end Langlands.Endoscopy.MW
