import Langlands.Stabilization.Geometric.Descent.BlockProjection
import Langlands.Stabilization.Geometric.Descent.SimultaneousBlocks

/-! # Simultaneous ordinary Jordan decomposition with the coefficient recursion -/

noncomputable section

open Langlands.Global Langlands.GroupScheme
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v w r

namespace Langlands.Stabilization.Geometric.Descent

open DistributionBasis.Block

/-- Characterize a common Jordan choice for the specified ordinary slices,
made before choosing the elliptic coefficients. -/
def OrdinaryJordanChoiceStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G Q : GlobalKGroup F}
    (q : GlobalCentralExtension G Q) {χ : q.globalKernel.Character}
    (S : Finset (Place F)) {T : GeometricTests χ S} (A : DistributionBasis χ S T)
    (W : Set (OrdinarySlice (q := q) A)),
    OrdinarySlice.Compatible W ↔
    ∃ L : ∀ p c, A.Block p c,
      (∀ X ∈ W, ∃! e : X.Orbits ≃ ↥(X.J.OrdinaryLabels (assemble L) X.part),
        ∀ a : X.Unip, X.J.ordinaryFamily (assemble L) X.part (e (X.orbit a)) = X.R.ordinary a) ∧
      (∀ a, (assemble L).invariant ((assemble L).orbital a) = A.invariant (A.orbital a)) ∧
      ∀ C : CoefficientFamilies.{u,v,w,r} A,
        ((C.onBlocks L).proper.Matches ↔ C.proper.Matches) ∧
        ((C.onBlocks L).EllipticInputs ↔ C.EllipticInputs) ∧
        (∀ k p, (C.onBlocks L).residualCoordinates k p = C.residualCoordinates k p) ∧
        (C.EllipticInputs →
          (∀ a, (C.onBlocks L).aEll ((assemble L).orbital a) = C.aEll (A.orbital a)) ∧
          (∀ (f : RawInvariant χ S) (K : ∀ i, Levels (G.component i).G) (a : χ.OrbitalClass S),
            f.Projection (q := q) (C.onBlocks L) ((assemble L).orbital a) K ↔
              f.Projection (q := q) C (A.orbital a) K) ∧
          (NoncentralComparison q (C.onBlocks L) ↔ NoncentralComparison q C) ∧
          (CentralComparison q (C.onBlocks L) ↔ CentralComparison q C))

end Langlands.Stabilization.Geometric.Descent
