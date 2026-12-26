import Langlands.Endoscopy.TransferFactor.SplittingInvariant

/-! # The splitting factor under a common square change of the root values -/

noncomputable section

namespace Langlands.Endoscopy.Tempered

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme TransferFactor
open scoped _root_.CategoryTheory.MonObj

universe u

/-- Multiplying all the `a`-data by a rational square preserves the set of
values of the splitting factor, for the same pinning and dual element. -/
def SquareSplittingStatement : Prop :=
  ∀ {F K : Type u} [Field F] [Field K] [Algebra F K]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [IsSepClosure F K]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom],
    IsConnectedReductive G →
    ∀ (a : AlgebraicFundamentalGroup.Choice F G) [IsAffineHom a.cover.X.hom]
      [LocallyOfFiniteType a.cover.X.hom] (d : GaloisPinningData F K a.cover)
      (A : splitCharacters F K a.torus → Kˣ) (sT : Multiplicative (a.lattice K) →* ℂˣ)
      (v : ℂˣ) (r : Fˣ),
      IsDeltaIValue F K a d (fun α => Units.map (algebraMap F K : F →* K) r ^ 2 * A α) sT v ↔
        IsDeltaIValue F K a d A sT v

end Langlands.Endoscopy.Tempered
