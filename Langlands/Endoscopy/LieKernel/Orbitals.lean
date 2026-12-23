import Langlands.Endoscopy.LieKernel.Analysis

/-! # Regular semisimple orbital integrals -/

namespace Langlands.Endoscopy.LieKernel

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open Langlands.AlgebraicGeometry.PointTopology HarmonicAnalysis MeasureTheory Filter _root_.Topology
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie Instances

universe u

/-- Absolute convergence and variation of the normalized orbital integrals,
including boundedness and compact support on each Cartan after zero extension. -/
def OrbitalsStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom], IsConnectedReductive G →
    ∀ (ψ : UnitaryAdditiveCharacter F) (P : Kernel G ψ),
      CoherentMeasures G P.dg P.measures →
      P.Converges ∧ ∀ f : SchwartzBruhat (Space G),
        (∀ (g : rationalPoints G) x, P.J (g • x) f = P.J x f) ∧
        (∀ x, Regular G x → ∀ᶠ y in 𝓝 x, P.J y f = P.J x f) ∧
        (∀ x, Regular G x → HasCompactSupport (fun v : Cartan G x => P.J v.val f)) ∧
        ∃ c : ℝ, 0 < c ∧ ∀ x, Regular G x → ‖P.J x f‖ ≤ c

end Langlands.Endoscopy.LieKernel
