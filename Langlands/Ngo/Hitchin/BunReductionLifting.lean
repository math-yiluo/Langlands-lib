import Langlands.Ngo.Hitchin.BunStack
import Langlands.GroupScheme.TorsorExtension
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-! # Infinitesimal lifting of reductions of bundles on a curve -/

universe u
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor

namespace Langlands.Ngo.Hitchin

set_option autoImplicit false

/-- Lift a reduction of a bundle along a smooth surjective homomorphism across
an affine square-zero thickening of the parameters, preserving the comparison. -/
def BunReductionLiftingStatement : Prop :=
  ∀ {k : Type u} [Field k] (X : Over (Spec (.of k)))
    [SmoothOfRelativeDimension 1 X.hom] [IsProper X.hom]
    {J K : GroupScheme X.left} [IsAffineHom J.X.hom] [Smooth J.X.hom]
    [IsAffineHom K.X.hom] [Smooth K.X.hom] (i : J ⟶ K),
    Smooth i.hom.hom.left → Surjective i.hom.hom.left →
    ∀ (C : CommRingCat.{u}) (I : Ideal C), I ^ 2 = ⊥ →
    ∀ (s : Spec C ⟶ Spec (.of k)),
      let j := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))
      let S : Over (Spec (.of k)) := Over.mk s
      let S₀ : Over (Spec (.of k)) := Over.mk (j ≫ s)
      let q : S₀ ⟶ S := Over.homMk j rfl
      let t := (Over.pullback X.hom).map q
      ∀ (Q : Bun X K S) (P₀ : Bun X J S₀)
        (a₀ : Along ((GroupScheme.baseChange (family X S₀).hom).map i) P₀
          ((Bun.restrict X K q).obj Q)),
        ∃ (P : Bun X J S) (a : Along ((GroupScheme.baseChange (family X S).hom).map i) P Q)
          (e : P₀ ⟶ (Bun.restrict X J q).obj P),
          e.iso.hom.left ≫ FppfTorsor.projection J t P ≫ a.hom.left =
            a₀.hom.left ≫ FppfTorsor.projection K t Q

end Langlands.Ngo.Hitchin
