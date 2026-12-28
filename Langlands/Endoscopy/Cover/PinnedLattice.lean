import Langlands.Endoscopy.Cover.QuasiSplit
import Langlands.Endoscopy.Rigid.RefinedCocycleProof

/-! # The lattices of the pinned maximal torus -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Cover

open Rigid LocalDuality TransferFactor

universe u

/-- The exact lattice sequence and the simple coroot coordinates on the
simply connected preimage torus of a rational pinning. -/
def PinnedLatticeStatement : Prop :=
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
    (H : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom H.X.hom]
    [LocallyOfFiniteType H.X.hom] (hH : IsConnectedReductive H)
    (d : GaloisPinningData F K H), IsRationalSplitting d →
    let a := pinnedChoice d hH
    let R := d.toSplitPinning.rootDatum
    let b := d.toSplitPinning.base
    let f := scLatticeMap F K H a
    let g := latticeProjection F K H hH a
    Function.Injective f.toLinearMap ∧ Function.Surjective g.toLinearMap ∧
    LinearMap.ker g.toLinearMap = LinearMap.range f.toLinearMap ∧
    IsLocallyConstant (torusAction F K a.torus) ∧
    ∃! e : Module.Basis b.support ℤ (a.scLattice K),
      (∀ i : b.support, f (e i) = R.coroot i) ∧
      ∃! π : (K ≃ₐ[F] K) →* Equiv.Perm b.support, IsLocallyConstant π ∧
        ∀ σ i, torusAction F K a.scTorus σ (e i) = e (π σ i)

end Langlands.Endoscopy.Cover
