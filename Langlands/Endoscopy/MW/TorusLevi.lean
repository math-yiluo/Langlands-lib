import Langlands.Endoscopy.MW.LeviCentralizer

/-! # Twisted centralizers of split tori -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme

universe u

namespace Langlands.Endoscopy.MW

/-- A geometrically nonempty twisted centralizer of a split torus is a Levi
space defined over the ground field. A cocharacter of the torus presents
the underlying parabolic and Levi. -/
def TorusLeviStatement : Prop :=
  ∀ {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))},
    IsConnectedReductive G → ∀ (θ : G ≅ G) {T : CommGroupScheme (Spec (CommRingCat.of F))},
    IsSplitTorus T.toGrp → ∀ i : T.toGrp ⟶ G,
    (twistedCentralizer θ i (Over.mk (toAlgebraicClosure F))).Nonempty →
      ∃ (ν : cocharacterLattice T) (A : LeviSpace θ),
        (Dynamic.parabolic (CommGroupScheme.groupHom ν ≫ i)).IsRepresentedBy A.i ∧
        Dynamic.centralizer (CommGroupScheme.groupHom ν ≫ i) = torusCentralizer i ∧
        SubgroupFunctor.range A.m = torusCentralizer i ∧
        ∀ U : Over (Spec (CommRingCat.of F)), twistedCentralizer θ i U = A.leviPoints θ U

end Langlands.Endoscopy.MW
