import Langlands.Ngo.Local.DiscArc
import Langlands.Ngo.Local.CameralArc
import Langlands.Ngo.LieRegular
import Langlands.Ngo.ChevalleyRestriction
import Langlands.Ngo.ToralDilation
import Langlands.GroupScheme.Lie.ElementCentralizerRepresentability
import Langlands.GroupScheme.Lie.RepresentationDifferential
import Mathlib.LinearAlgebra.Matrix.Rank

/-! # Inertia and the reduction of the integral adjoint kernel pairing -/

universe u v w
open AlgebraicGeometry CategoryTheory Langlands.GroupScheme Langlands.GroupScheme.Lie

namespace Langlands.Ngo.Local

/-- On the geometric disc, the generic nullity is the torus rank and the
reduced pairing of integral left and right kernels has rank at most the
dimension of the inertia fixed space. -/
def DiscInertiaRankStatement : Prop :=
  ∀ {k K : Type u} [Field k] [Field K] [Algebra k K] [IsAlgClosed K]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    {p : SplitPinning G} {b : SchemeAction G (vectorScheme G)}
    {χ : vectorScheme G ⟶ toralBase k p.rootDatum},
    GoodCharacteristic k p.base → RepresentsAdjoint G b → IsCharacteristicMap p χ →
    ∀ {n : ℕ} (c : FiniteCoordinates G n) (Y : Additive (lieKernel G (PowerSeries K)))
      (a : toralInvariants k p.rootDatum →ₐ[k] PowerSeries K),
      vectorPoints G (PowerSeries K) Y ≫ χ = toralBasePoints k p.rootDatum _ a →
      a (rootDiscriminant k p.rootDatum) ≠ 0 →
      ∀ (x : toralAlgebra K (characterLattice p.torus) →ₐ[K] GeometricClosure K)
        (hx : HasFreeOrbit (LaurentSeries K) (toralAction K p.rootDatum) x),
        IsCameralLift (extendArc a) x →
        let A := (adjointRepresentation c).tangentMatrix (PowerSeries K) Y.toMul
        let r := Module.finrank ℤ (characterLattice p.torus)
        (A.map (algebraMap (PowerSeries K) (LaurentSeries K))).rank + r = n ∧
        ∀ {I : Type v} {J : Type w} [Fintype J]
          (H : Matrix I (Fin n) (PowerSeries K)) (V : Matrix (Fin n) J (PowerSeries K)),
          H * A = 0 → A * V = 0 →
          ((H * V).map PowerSeries.constantCoeff).rank + cameralConductor p.rootDatum x hx ≤ r

end Langlands.Ngo.Local
