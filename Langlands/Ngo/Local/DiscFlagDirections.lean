import Langlands.Ngo.Local.DiscFlagIndex
import Langlands.Ngo.Local.DiscFlagKernel
import Langlands.Ngo.Local.DiscFlagLattice

/-! # Bounding independent directions by the Lie defect -/

universe u
open AlgebraicGeometry CategoryTheory Langlands.GroupScheme Langlands.GroupScheme.Lie
open scoped Matrix

namespace Langlands.Ngo.Local

set_option maxHeartbeats 2000000 in
/-- A uniform adjoint pairing and a dimension bound for independent
lattice directions with isotropic image and controlled toral lifts. -/
def DiscFlagDirectionsStatement : Prop :=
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
    ∀ {n : ℕ} (C : FiniteCoordinates G n),
      ∃ S : Matrix (Fin n) (Fin n) k, Sᵀ = S ∧ IsUnit S.det ∧
        (∀ (R : Type u) [CommRing R] [Algebra k R],
          let B := S.map (algebraMap k R)
          (∀ g : AffinePoints G R,
            let M := ((adjointRepresentation C).affineMatrix (.of k R) g).val
            Mᵀ * B * M = B) ∧
          ∀ Y : lieKernel G R,
            let A := (adjointRepresentation C).tangentMatrix R Y
            Aᵀ * B = -(B * A)) ∧
        ∀ (Y : Additive (lieKernel G (PowerSeries K)))
          (a : toralInvariants k p.rootDatum →ₐ[k] PowerSeries K),
          vectorPoints G (PowerSeries K) Y ≫ χ = toralBasePoints k p.rootDatum _ a →
          a (rootDiscriminant k p.rootDatum) ≠ 0 →
          ∀ [Module.Finite (PowerSeries K) (cameralAlgebra (extendArc a))]
            (x : toralAlgebra K (characterLattice p.torus) →ₐ[K] GeometricClosure K),
            HasFreeOrbit (LaurentSeries K) (toralAction K p.rootDatum) x →
            IsCameralLift (extendArc a) x →
            ∀ (ξ : lieKernel p.torus.toGrp (GeometricClosure K))
              (g : AffinePoints G (GeometricClosure K)),
              let E := GeometricClosure K
              let D := integralClosure (PowerSeries K) E
              let e := IsScalarTower.toAlgHom k D E
              let i := IsScalarTower.toAlgHom k (PowerSeries K) E
              (∀ m, x (toralLinear K m) = (characterValue m ξ.val : DualNumber E).snd) →
              adjoint G E g (toralVector p ξ) = lieKernelMapLinear G i Y →
              ∀ (W : Submodule K (Fin n → K))
                (U : Submodule (PowerSeries K) (Fin n → PowerSeries K)) (h : ℕ),
                let t := (PowerSeries.X : PowerSeries K)
                let A := (adjointRepresentation C).tangentMatrix (PowerSeries K) Y.toMul
                let B := S.map (algebraMap k (PowerSeries K))
                n = Module.finrank ℤ (characterLattice p.torus) +
                  2 * Module.finrank K ((Fin n → K) ⧸ W) →
                (∀ y : Fin n → PowerSeries K, PowerSeries.constantCoeff ∘ y ∈ W →
                  t ^ h • y ∈ U) →
                (∀ u ∈ U, ∀ v ∈ U, t ^ (2 * h + 1) ∣ u ⬝ᵥ (B *ᵥ (A *ᵥ v))) →
                (∀ u ∈ U, A *ᵥ u = 0 → ∃ z : lieKernel p.torus.toGrp D,
                  i ∘ u = i t ^ h • C.equiv (.of k E) (adjoint G E g
                    (toralVector p (lieKernelMap p.torus.toGrp e z)))) →
                ∀ {s : ℕ} (v : (Fin s → K) →ₗ[K] (Fin n → PowerSeries K)),
                  (∀ a, v a ∈ U) →
                  (∀ a y, PowerSeries.constantCoeff ∘ y ∈ W → t ^ h • y = v a → a = 0) →
                  s ≤ lieDefectDimension (extendArc a)

end Langlands.Ngo.Local
