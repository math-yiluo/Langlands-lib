import Langlands.GroupScheme.RelativeIdentityComponentStatements

/-! # Descent to finitely generated subrings for smooth connected commutative groups -/

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.CommGroupScheme

/-- A smooth commutative group with geometrically connected fibres over an affine base
admits a model with the same properties over a finitely generated subring. -/
def SmoothConnectedSubalgebraDescentStatement : Prop :=
  ∀ (A : CommRingCat.{u}) (G : CommGroupScheme (Spec A)),
    Smooth G.X.hom → GeometricallyConnected G.X.hom →
    ∃ (T : Subalgebra ℤ A), T.FG ∧
      ∃ (H : CommGroupScheme (Spec (CommRingCat.of ↥T))),
        Smooth H.X.hom ∧ GeometricallyConnected H.X.hom ∧
          Nonempty (G.toGrp ≅ (GroupScheme.baseChange
            (Spec.map (CommRingCat.ofHom (algebraMap ↥T A)))).obj H.toGrp)

end Langlands.CommGroupScheme
