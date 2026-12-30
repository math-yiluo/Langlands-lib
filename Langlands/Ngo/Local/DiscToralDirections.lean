import Langlands.Ngo.Local.CameralArc
import Langlands.Ngo.ToralCentralizer
import Langlands.Ngo.ChevalleyRestriction

/-! # Integral toral directions and the invariant values on a line -/

universe u
open AlgebraicGeometry CategoryTheory Langlands.GroupScheme

namespace Langlands.Ngo.Local

/-- A simultaneous conjugate of two integral vectors has an integral toral
slope, and the invariant functions along the toral line are Galois fixed.
A single linear map recovers toral Lie vectors from their coordinates over
the residue field. -/
def DiscToralDirectionsStatement : Prop :=
  ∀ {k K : Type u} [Field k] [Field K] [Algebra k K]
    [Algebra k (GeometricClosure K)] [IsScalarTower k K (GeometricClosure K)]
    [IsScalarTower k (PowerSeries K) (GeometricClosure K)]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    {p : SplitPinning G} {χ : Lie.vectorScheme G ⟶ toralBase k p.rootDatum},
    IsCharacteristicMap p χ →
    ∃ T : (characterLattice p.torus →ₗ[ℤ] K) →ₗ[K] Additive (lieKernel G K),
      (∀ (z : lieKernel p.torus.toGrp K) (d : characterLattice p.torus →ₗ[ℤ] K),
        (∀ m, d m = (Lie.characterValue m z.val : DualNumber K).snd) → T d = toralVector p z) ∧
      ∀ {D : Type u} [CommRing D] [Algebra k D] (e : D →ₐ[k] GeometricClosure K),
        Function.Injective e → (∀ a, IsIntegral (PowerSeries K) a → a ∈ e.range) →
        ∀ (g : Lie.AffinePoints G (GeometricClosure K))
          (Y V : Additive (lieKernel G (PowerSeries K)))
          (ξ z : lieKernel p.torus.toGrp (GeometricClosure K))
          (x : toralAlgebra K (characterLattice p.torus) →ₐ[K] GeometricClosure K),
          (∀ m, x (toralLinear K m) = (Lie.characterValue m ξ.val : DualNumber (GeometricClosure K)).snd) →
          let j := IsScalarTower.toAlgHom k (PowerSeries K) (GeometricClosure K)
          adjoint G _ g (toralVector p ξ) = lieKernelMapLinear G j Y →
          adjoint G _ g (toralVector p z) = lieKernelMapLinear G j V →
          ∃ (w : lieKernel p.torus.toGrp D) (d : characterLattice p.torus →ₗ[ℤ] D)
            (b : K → toralAlgebra K (characterLattice p.torus) →ₐ[K] GeometricClosure K),
            lieKernelMap p.torus.toGrp e w = z ∧
            (∀ m, d m = (Lie.characterValue m w.val : DualNumber D).snd) ∧
            (∀ t m, b t (toralLinear K m) =
              x (toralLinear K m) + algebraMap K (GeometricClosure K) t * e (d m)) ∧
            ∀ t (σ : Inertia K) (f : toralInvariants K p.rootDatum), σ (b t f.val) = b t f.val

end Langlands.Ngo.Local
