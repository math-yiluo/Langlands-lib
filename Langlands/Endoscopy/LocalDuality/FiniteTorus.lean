import Langlands.Endoscopy.LocalDuality.TorusCup
import Langlands.GaloisCohomology.Local.TateClass

/-! # Torus duality over one finite Galois splitting field -/

noncomputable section

namespace Langlands.Endoscopy.LocalDuality

open _root_.AlgebraicGeometry GroupScheme GroupScheme.TorusPointsTensorGalois
open GaloisCohomology.Local Tate
open scoped _root_.CategoryTheory.MonObj

universe u

/-- The target of the local class map for a torus. -/
abbrev TorusClasses (F K : Type u) [Field F] [Field K] [Algebra F K]
    (T : CommGroupScheme (Spec (CommRingCat.of F))) :=
  Multiplicative (TorsionCoinvariants (torusAction F K T))

/-- Compute the class map using any one splitting field. Its compatibility
with every fixed character uses the exponential cup over that same field. -/
def FiniteTorusDuality : Prop :=
  ∀ (F E K : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Field E] [Field K] [Algebra F E] [Algebra F K]
    [Algebra E K] [IsScalarTower F E K] [IsSepClosure F K]
    [FiniteDimensional F E] [IsGalois F E] (T : CommGroupScheme (Spec (CommRingCat.of F))),
    IsTorus T.toGrp → IsSplitTorus (baseChanged F E T).toGrp →
    Finite (TorusH1 F K T) ∧ ∃ d : TorusH1 F K T ≃* TorusClasses F K T,
      ∀ (κ : fixedDual (torusAction F K T)) (y : TorusH1 F K T),
        HasTorusValueOver F E K T κ y (torsionRestriction (torusAction F K T) κ (d y))

/-- Reduction to finite tensor cohomology, the local fundamental class,
the exponential cup formula and the comparison with geometric points. -/
def FiniteTorusDualityStatement : Prop :=
  FreeTensorCupStatement.{u} → NormZeroCocycleStatement.{u} → FiniteTensorStatement.{u} →
  FiniteInvariantStatement.{u} → LocalTateClassStatement.{u} → ExponentialCupStatement.{u} →
  TorusSplittingStatement.{u} → FiniteTorusDuality.{u}

end Langlands.Endoscopy.LocalDuality
