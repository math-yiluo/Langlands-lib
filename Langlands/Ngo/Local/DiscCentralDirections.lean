import Langlands.Ngo.Local.DiscToralKernel
import Langlands.Ngo.Local.DiscAdjointMatrix

/-! # Centralizing directions in a Borel frame -/

universe u
open AlgebraicGeometry Langlands.GroupScheme Langlands.GroupScheme.Lie
open scoped Matrix

namespace Langlands.Ngo.Local

/-- A scaled centralizing direction admits a toral lift over a subring
if in a Borel frame the unscaled vector is defined over that subring
modulo the positive unipotent Lie algebra. -/
def DiscCentralDirectionsStatement : Prop :=
  ∀ {k R D E : Type u} [Field k] [CommRing R] [CommRing D] [Field E]
    [Algebra k R] [Algebra k D] [Algebra k E]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    (p : SplitPinning G), GoodCharacteristic k p.base →
    ∀ {n : ℕ} (C : FiniteCoordinates G n) (i : R →ₐ[k] E) (e : D →ₐ[k] E),
      Function.Injective e →
      ∀ (Y : Additive (lieKernel G R)) (ξ : lieKernel p.torus.toGrp E)
        (x : toralAlgebra k (characterLattice p.torus) →ₐ[k] E),
        IsToralTangent ξ x → IsUnit (x (rootDiscriminant k p.rootDatum).val) →
        ∀ (g q : AffinePoints G E),
          adjoint G E g (toralVector p ξ) = lieKernelMapLinear G i Y →
          q ∈ (Dynamic.parabolic p.positiveGm).carrier _ →
          ∀ (r : E) (v : Fin n → R) (y : Additive (lieKernel G E))
            (w : Additive (lieKernel G D)), r ≠ 0 →
            (adjointRepresentation C).tangentMatrix R Y.toMul *ᵥ v = 0 →
            i ∘ v = r • C.equiv (.of k E) (adjoint G E g y) →
            adjoint G E q y - lieKernelMapLinear G e w ∈ (Dynamic.unipotent p.positiveGm).lie E →
            ∃ z : lieKernel p.torus.toGrp D,
              i ∘ v = r • C.equiv (.of k E) (adjoint G E g
                (toralVector p (lieKernelMap p.torus.toGrp e z)))

end Langlands.Ngo.Local
