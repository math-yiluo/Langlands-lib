import Langlands.Ngo.Local.DiscFlagDirections
import Langlands.Ngo.PrincipalBorel
import Langlands.GroupScheme.Lie.FieldAlgebraLie

/-! # Bounding variations with a common integral flag frame -/

universe u
open AlgebraicGeometry CategoryTheory Langlands.GroupScheme Langlands.GroupScheme.Lie
open scoped Matrix CategoryTheory.MonObj Langlands.GroupScheme.Lie.FieldLie

namespace Langlands.Ngo.Local

set_option maxHeartbeats 2500000 in
/-- Bound directions independent modulo the Iwahori Lie lattice from
normalized data on a basis in a single integral frame. -/
def DiscFlagSpanBoundStatement : Prop :=
  ∀ {k K : Type u} [Field k] [Field K] [Algebra k K] [IsAlgClosed K]
    [Algebra k (GeometricClosure K)] [IsScalarTower k K (GeometricClosure K)]
    [IsScalarTower k (PowerSeries K) (GeometricClosure K)]
    [Algebra k (integralClosure (PowerSeries K) (GeometricClosure K))]
    [IsScalarTower k (PowerSeries K) (integralClosure (PowerSeries K) (GeometricClosure K))]
    [IsScalarTower k (integralClosure (PowerSeries K) (GeometricClosure K)) (GeometricClosure K)]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    {p : SplitPinning G} {b : SchemeAction G (vectorScheme G)}
    {χ : vectorScheme G ⟶ toralBase k p.rootDatum},
    GoodCharacteristic k p.base → RepresentsAdjoint G b → IsCharacteristicMap p χ →
    ∀ {n : ℕ} (C : FiniteCoordinates G n)
      (Y : Additive (lieKernel G (PowerSeries K)))
      (a : toralInvariants k p.rootDatum →ₐ[k] PowerSeries K),
      vectorPoints G (PowerSeries K) Y ≫ χ = toralBasePoints k p.rootDatum _ a →
      a (rootDiscriminant k p.rootDatum) ≠ 0 →
      ∀ [Module.Finite (PowerSeries K) (cameralAlgebra (extendArc a))]
        (x : toralAlgebra K (characterLattice p.torus) →ₐ[K] GeometricClosure K),
        HasFreeOrbit (LaurentSeries K) (toralAction K p.rootDatum) x →
        IsCameralLift (extendArc a) x →
        let E := GeometricClosure K
        let D := integralClosure (PowerSeries K) E
        let e := IsScalarTower.toAlgHom k D E
        let i := IsScalarTower.toAlgHom k (PowerSeries K) E
        let j := IsScalarTower.toAlgHom k (PowerSeries K) D
        let P := Dynamic.parabolic p.positiveGm
        let U := Dynamic.unipotent p.positiveGm
        let W := (P.lie K).map (C.equiv (.of k K)).toLinearMap
        let Z := lieKernelMapLinear G i Y
        ∀ (ξ : lieKernel p.torus.toGrp E) (g q : AffinePoints G E)
          (u : AffinePoints G D) (r : D →ₐ[k] K),
          (∀ m, x (toralLinear K m) = (characterValue m ξ.val : DualNumber E).snd) →
          adjoint G E g (toralVector p ξ) = Z →
          q ∈ P.carrier _ → affineMap G e u = q * g⁻¹ →
          (∀ c, r (j c) = PowerSeries.constantCoeff c) →
          lieKernelMapLinear G r (lieKernelMapLinear G j Y) ∈ P.lie K →
          n = Module.finrank ℤ (characterLattice p.torus) +
            2 * Module.finrank K ((Fin n → K) ⧸ W) →
          ∀ {s : ℕ} (v : (Fin s → K) →ₗ[K] (Fin n → PowerSeries K)) (h : ℕ),
            let t := (PowerSeries.X : PowerSeries K)
            (∀ l : Fin s, ∃ z : Additive (lieKernel G E),
              i ∘ v (Pi.single l 1) = i t ^ h • C.equiv (.of k E) z ∧
              (∃ c : Additive (lieKernel G D), lieKernelMapLinear G r c ∈ P.lie K ∧
                ∃ d : lieKernel p.torus.toGrp D,
                  adjoint G E (affineMap G e u) (z - lieKernelMapLinear G e c) -
                    toralVector p (lieKernelMap p.torus.toGrp e d) ∈ U.lie E) ∧
              (∃ w : Additive (lieKernel G D), lieKernelMapLinear G r w ∈ U.lie K ∧
                ⁅Z, z⁆ = lieKernelMapLinear G e w)) →
            (∀ b y, PowerSeries.constantCoeff ∘ y ∈ W → t ^ h • y = v b → b = 0) →
            s ≤ lieDefectDimension (extendArc a)

end Langlands.Ngo.Local

