import Langlands.Ngo.Local.DiscInertiaRank
import Langlands.Ngo.Local.LieDefect

/-! # An index bound for lattices in the adjoint representation -/

universe u
open AlgebraicGeometry CategoryTheory Langlands.GroupScheme Langlands.GroupScheme.Lie
open scoped Matrix

namespace Langlands.Ngo.Local

set_option maxHeartbeats 1600000 in
/-- For an adjoint operator, the index of a lattice enlargement with
controlled pairing on its centralizer is bounded by the Lie defect. -/
def DiscFlagIndexStatement : Prop :=
  ∀ {k K : Type u} [Field k] [Field K] [Algebra k K] [IsAlgClosed K]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    {p : SplitPinning G} {b : SchemeAction G (vectorScheme G)}
    {χ : vectorScheme G ⟶ toralBase k p.rootDatum},
    GoodCharacteristic k p.base → RepresentsAdjoint G b → IsCharacteristicMap p χ →
    ∀ {n : ℕ} (C : FiniteCoordinates G n) (Y : Additive (lieKernel G (PowerSeries K)))
      (a : toralInvariants k p.rootDatum →ₐ[k] PowerSeries K),
      vectorPoints G (PowerSeries K) Y ≫ χ = toralBasePoints k p.rootDatum _ a →
      a (rootDiscriminant k p.rootDatum) ≠ 0 →
      ∀ [Module.Finite (PowerSeries K) (cameralAlgebra (extendArc a))]
        (x : toralAlgebra K (characterLattice p.torus) →ₐ[K] GeometricClosure K)
        (hx : HasFreeOrbit (LaurentSeries K) (toralAction K p.rootDatum) x),
        IsCameralLift (extendArc a) x →
        ∀ (Ω : Type u) [Field Ω] [Algebra K Ω]
          (P L S : Matrix (Fin n) (Fin n) (PowerSeries Ω)) (N h : ℕ),
          let r := Module.finrank ℤ (characterLattice p.torus)
          let t := (PowerSeries.X : PowerSeries Ω)
          let A := ((adjointRepresentation C).tangentMatrix (PowerSeries K) Y.toMul).map
            (PowerSeries.map (algebraMap K Ω))
          n = r + 2 * N → IsUnit S.det → Aᵀ * S = -(S * A) →
          (P * L).det ∣ t ^ (h * n + N) →
          (∃ B : Matrix (Fin n) (Fin n) (PowerSeries Ω),
            Pᵀ * S * A * P = t ^ (2 * h + 1) • B) →
          (∀ V W : Matrix (Fin n) (Fin r) (PowerSeries Ω),
            A * (P * V) = 0 → A * (P * W) = 0 →
            ∃ D : Matrix (Fin r) (Fin r) (PowerSeries Ω),
              (P * W)ᵀ * S * (P * V) = t ^ (2 * h) • D ∧
              (D.map PowerSeries.constantCoeff).rank + cameralConductor p.rootDatum x hx ≤ r) →
          Module.Finite Ω ((Fin n → PowerSeries Ω) ⧸ LinearMap.range L.mulVecLin) ∧
          Module.finrank Ω ((Fin n → PowerSeries Ω) ⧸ LinearMap.range L.mulVecLin) ≤
            lieDefectDimension (extendArc a)

end Langlands.Ngo.Local
