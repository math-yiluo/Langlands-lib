import Langlands.Ngo.Hitchin.PicardExtension
import Mathlib.AlgebraicGeometry.Geometrically.Connected
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-! # Comparing Picard components of two models on a curve -/

universe u
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme

namespace Langlands.Ngo.Hitchin

set_option autoImplicit false

/-- Over a smooth proper connected curve over an algebraically closed field,
extension along a homomorphism of smooth affine commutative groups with
connected geometric fibres induces a bijection on Picard components if the
homomorphism is an isomorphism over a nonempty open. -/
def PicardModelComponentsStatement : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] (X : Over (Spec (.of k)))
    [SmoothOfRelativeDimension 1 X.hom] [IsProper X.hom] [GeometricallyConnected X.hom]
    {J K : CommGroupScheme X.left}
    [IsAffineHom J.X.hom] [Smooth J.X.hom] [GeometricallyConnected J.X.hom]
    [IsAffineHom K.X.hom] [Smooth K.X.hom] [GeometricallyConnected K.X.hom]
    (i : J ⟶ K) (V : X.left.Opens), (V : Set X.left).Nonempty →
      IsIso ((CommGroupScheme.baseChange V.ι).map i) →
      Function.Bijective (picardComponentsMap X i)

end Langlands.Ngo.Hitchin
