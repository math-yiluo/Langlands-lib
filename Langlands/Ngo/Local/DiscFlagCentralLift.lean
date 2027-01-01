import Langlands.Ngo.Local.DiscToralKernel
import Langlands.Ngo.Local.DiscAdjointMatrix

/-! # Lifting centralizing vectors in the span of flag directions -/

universe u
open AlgebraicGeometry Langlands.GroupScheme Langlands.GroupScheme.Lie
open scoped CategoryTheory.MonObj Matrix

namespace Langlands.Ngo.Local

/-- If each normalized generator has a lift modulo the positive unipotent Lie
algebra in a common Borel frame, then the centralizing vectors of the span
have normalized toral lifts. -/
def DiscFlagCentralLiftStatement : Prop :=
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
          ∀ (j : R →ₐ[k] D), e.comp j = i → ∀ (r : E), r ≠ 0 →
            ∀ (T : Set (Fin n → R)),
              (∀ v ∈ T, ∃ x : Additive (lieKernel G E),
                i ∘ v = r • C.equiv (.of k E) x ∧ ∃ w : Additive (lieKernel G D),
                  adjoint G E (q * g⁻¹) x - lieKernelMapLinear G e w ∈
                    (Dynamic.unipotent p.positiveGm).lie E) →
              ∀ v ∈ Submodule.span R T,
                (adjointRepresentation C).tangentMatrix R Y.toMul *ᵥ v = 0 →
                ∃ z : lieKernel p.torus.toGrp D,
                  i ∘ v = r • C.equiv (.of k E) (adjoint G E g
                    (toralVector p (lieKernelMap p.torus.toGrp e z)))

end Langlands.Ngo.Local

