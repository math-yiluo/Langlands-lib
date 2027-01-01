import Langlands.Stabilization.Descent.ExceptionalParameters

/-! # The rational model of a particular twisted space -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Descent.DescentGeometry

open GroupScheme GeometricCoefficients

/-- The witnesses in `Triplet.Particular`, including the rational point
that changes the chart origin to the pinned one. -/
structure Host {F : Type} [Field F] [NumberField F] (X : Triplet F) where
  trivial : X.a = 1
  E : Type
  [field : Field E]
  [algebra : Algebra F E]
  [finite : FiniteDimensional F E]
  H : GroupScheme (Spec (CommRingCat.of E))
  [affineHom : IsAffineHom H.X.hom]
  [affine : IsAffine H.X.left]
  [finiteType : LocallyOfFiniteType H.X.hom]
  sc : IsSimplyConnected H
  pin : SplitPinning H
  θ : pin.Iso pin
  e : X.group.G ≅ AffineWeil.groupScheme F E H
  a : rationalPoints X.group.G
  diagram : Triplet.ParticularDiagram pin θ
  twist : (X.twist ≪≫ X.group.G.innerIso a) ≪≫ e = e ≪≫ AffineWeil.mapIso F E θ.groupIso

attribute [instance] Host.field Host.algebra Host.finite Host.affineHom Host.affine
  Host.finiteType

/-- The particular models have positive simply connected dimension. -/
def ParticularHostStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] (X : Triplet F),
    (X.Particular ↔ Nonempty (Host X)) ∧ (X.Particular → 0 < X.dimSC)

end Langlands.Stabilization.Descent.DescentGeometry
