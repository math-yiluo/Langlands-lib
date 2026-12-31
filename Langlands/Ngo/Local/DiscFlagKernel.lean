import Langlands.Ngo.Local.DiscAdjointMatrix
import Langlands.Ngo.Local.DiscToralDirections
import Mathlib.LinearAlgebra.Matrix.Rank

/-! # Scaled toral directions in an adjoint lattice -/

universe u
open AlgebraicGeometry CategoryTheory Langlands.GroupScheme Langlands.GroupScheme.Lie
open scoped Matrix

namespace Langlands.Ngo.Local

set_option maxHeartbeats 1600000 in
/-- If both families of columns are conjugates of integral toral directions
multiplied by the same power of the uniformizer, their normalized pairing
is integral with rank after reduction bounded by the inertia fixed dimension. -/
def DiscFlagKernelStatement : Prop :=
  ∀ {k K : Type u} [Field k] [Field K] [Algebra k K] [IsAlgClosed K]
    [Algebra k (GeometricClosure K)] [IsScalarTower k K (GeometricClosure K)]
    [IsScalarTower k (PowerSeries K) (GeometricClosure K)]
    [Algebra k (integralClosure (PowerSeries K) (GeometricClosure K))]
    [IsScalarTower k (PowerSeries K) (integralClosure (PowerSeries K) (GeometricClosure K))]
    [IsScalarTower k (integralClosure (PowerSeries K) (GeometricClosure K)) (GeometricClosure K)]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    {p : SplitPinning G} {χ : vectorScheme G ⟶ toralBase k p.rootDatum},
    IsCharacteristicMap p χ →
    ∀ {n : ℕ} (C : FiniteCoordinates G n)
      (x : toralAlgebra K (characterLattice p.torus) →ₐ[K] GeometricClosure K)
      (hx : HasFreeOrbit (LaurentSeries K) (toralAction K p.rootDatum) x)
      (ξ : lieKernel p.torus.toGrp (GeometricClosure K))
      (g : AffinePoints G (GeometricClosure K)) (Y : Additive (lieKernel G (PowerSeries K)))
      (S : Matrix (Fin n) (Fin n) k),
      let E := GeometricClosure K
      let D := integralClosure (PowerSeries K) E
      let e := IsScalarTower.toAlgHom k D E
      let i := IsScalarTower.toAlgHom k (PowerSeries K) E
      let M := ((adjointRepresentation C).affineMatrix (.of k E) g).val
      let B := S.map (algebraMap k E)
      (∀ m, x (toralLinear K m) = (characterValue m ξ.val : DualNumber E).snd) →
      adjoint G E g (toralVector p ξ) = lieKernelMapLinear G i Y → Mᵀ * B * M = B →
      ∀ {r : ℕ} (h : ℕ) (V W : Matrix (Fin n) (Fin r) (PowerSeries K)),
        let t := (PowerSeries.X : PowerSeries K)
        let lift (v : Fin n → PowerSeries K) :=
          ∃ z : lieKernel p.torus.toGrp D,
            i ∘ v = i t ^ h • C.equiv (.of k E) (adjoint G E g
              (toralVector p (lieKernelMap p.torus.toGrp e z)))
        (∀ j, lift (V.col j)) → (∀ j, lift (W.col j)) →
        ∃ H : Matrix (Fin r) (Fin r) (PowerSeries K),
          Wᵀ * S.map (algebraMap k (PowerSeries K)) * V = t ^ (2 * h) • H ∧
          (H.map PowerSeries.constantCoeff).rank + cameralConductor p.rootDatum x hx ≤
            Module.finrank ℤ (characterLattice p.torus)

end Langlands.Ngo.Local
