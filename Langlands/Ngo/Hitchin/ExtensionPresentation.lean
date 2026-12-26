import Langlands.Ngo.Hitchin.BunStack
import Langlands.GroupScheme.TorsorExtension
import Langlands.AlgebraicGeometry.Stacks.SchemeAtlas
import Mathlib.AlgebraicGeometry.Morphisms.Proper

/-! # Extending a smooth presentation of bundles along a smooth surjection -/

universe u
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme

namespace Langlands.Ngo.Hitchin

set_option autoImplicit false

/-- Let `X` be a proper smooth curve over a field and `i : J ⟶ K` a smooth surjective
homomorphism of smooth affine commutative groups over `X`, such that every `K`-bundle on
the base change of `X` to an algebraically closed field comes from a `J`-bundle. If a
family of `J`-bundles over `U` is a smooth surjective presentation of the stack of
`J`-bundles, then any family of `K`-bundles over `U` receiving an equivariant map from it
is a smooth surjective presentation of the stack of `K`-bundles. -/
def ExtensionPresentationStatement : Prop :=
  ∀ {k : Type u} [Field k] (X : Over (Spec (.of k)))
    [SmoothOfRelativeDimension 1 X.hom] [IsProper X.hom]
    {J K : CommGroupScheme X.left} [IsAffineHom J.X.hom] [Smooth J.X.hom]
    [IsAffineHom K.X.hom] [Smooth K.X.hom] (i : J ⟶ K),
    Smooth (CommGroupScheme.groupHom i).hom.hom.left →
    Surjective (CommGroupScheme.groupHom i).hom.hom.left →
    (∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (c : Spec (.of Ω) ⟶ Spec (.of k))
      (R : Bun X K.toGrp (Over.mk c)), ∃ P : Bun X J.toGrp (Over.mk c),
        Nonempty (FppfTorsor.Along ((GroupScheme.baseChange (family X (Over.mk c)).hom).map
          (CommGroupScheme.groupHom i)) P R)) →
    ∀ {U : Over (Spec (.of k))} (P : Bun X J.toGrp U) (Q : Bun X K.toGrp U),
      Nonempty (FppfTorsor.Along ((GroupScheme.baseChange (family X U).hom).map
        (CommGroupScheme.groupHom i)) P Q) →
      Langlands.AlgebraicGeometry.Stacks.IsSmoothSurjectivePresentation (bunStack X J.toGrp)
        ((bunStackEquivalence X J.toGrp U).functor.obj P) →
      Langlands.AlgebraicGeometry.Stacks.IsSmoothSurjectivePresentation (bunStack X K.toGrp)
        ((bunStackEquivalence X K.toGrp U).functor.obj Q)

end Langlands.Ngo.Hitchin
