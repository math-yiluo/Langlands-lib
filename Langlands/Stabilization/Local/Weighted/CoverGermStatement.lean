import Langlands.Stabilization.Local.Weighted.CoverWeightedStatement
import Langlands.Stabilization.Local.Weighted.CoverUnipotentStatement

/-! # Passage of unipotent Shalika germs from a covering -/

noncomputable section
open Filter
namespace Langlands.Stabilization.Local.Weighted
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer TraceFormula.Local
open Endoscopy.GeometricTransfer HarmonicAnalysis
open scoped Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj
attribute [local instance] twistedPointTotallyDisconnected

universe w
namespace CentralCoverChart
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G S : SourceSpace F}

/-- One pair of Levi rows with representatives mapping to a prescribed common
set in the ambient group. The star row can vary with the special compact. -/
structure GermRow (C : CentralCoverChart G S) (V : Finset (rationalPoints G.G)) where
  M : SourceSpace F
  N : SourceSpace F
  D : CentralCoverChart M N
  L : SourceLevi G M
  K : SourceLevi S N
  square : C.LeviPassage D L K
  cuts : HasCuts M D.downstairs
  T : D.Passage
  U : Finset (rationalPoints M.G)
  reps : D.Representatives U
  common : U.map ⟨L.L.chart.i,L.L.chart.inj⟩ = V
  J : sourceGeom M →ₗ[ℂ] Distribution (rationalPoints G.G)
  W : rationalPoints G.G → sourceGeom N →ₗ[ℂ] Distribution (rationalPoints S.G)

namespace GermRow
variable {C : CentralCoverChart G S} {V : Finset (rationalPoints G.G)} (R : C.GermRow V)

abbrev downstairs := geomIn R.M R.D.downstairs
abbrev upstairs := geomIn R.N R.D.upstairs

def forward : R.upstairs →ₗ[ℂ] R.downstairs := R.D.includeImage.comp R.T.forward

def target : R.downstairs →ₗ[ℂ] Distribution (rationalPoints G.G) :=
  R.J.comp (ambient R.M R.D.downstairs)

def star (u : rationalPoints G.G) : R.upstairs →ₗ[ℂ] Distribution (rationalPoints S.G) :=
  (R.W u).comp (ambient R.N R.D.upstairs)

/-- Span on which the integral comparison follows from measured realizations. -/
def realized : Submodule ℂ R.upstairs :=
  Submodule.span ℂ (C.weightedGenerators.{w} R.D R.L R.K R.U R.J (fun u => R.W (R.L.L.chart.i u)))

end GermRow
end CentralCoverChart
open CentralCoverChart

/-- The inductive comparison of III.3.4 (i), with expansions on the given filter
and a single family of proper star germs for all special compacts. -/
def CoverGermLaws : Prop :=
  ArthurTermsStatement.{w} →
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {G S : SourceSpace F}
    (C : CentralCoverChart G S) (T : C.Passage), C.fullImage.Normal →
    (∀ y ∈ C.upstairs, ∀ x, x⁻¹ * y * x ∈ C.upstairs) → HasCuts G C.downstairs →
    unip G ≤ geomIn G C.downstairs → ∀ [FiniteDimensional ℂ (unip G)]
    (P : unip S →ₗ[ℂ] unip G),
    (∀ a : unip S, ∃ b : geomIn S C.upstairs, b.val = a.val ∧ (T.forward b).val = (P a).val) →
    ∀ (V : Finset (rationalPoints G.G)) (R : C.GermRow V) (I : Type) [Fintype I]
      (A : I → C.GermRow V) (r : Filter R.upstairs)
      (g : R.downstairs →ₗ[ℂ] unip G) (s : R.upstairs →ₗ[ℂ] unip S)
      (h : ∀ i, R.downstairs →ₗ[ℂ] (A i).downstairs) (k : ∀ i, R.upstairs →ₗ[ℂ] (A i).upstairs),
    (∀ᶠ δ in r, δ ∈ R.realized.{w}) →
    (∀ i, ∀ᶠ δ in r, k i δ ∈ (A i).realized.{w}) →
    (∀ i, ∀ᶠ δ in r, h i (R.forward δ) = (A i).forward (k i δ)) →
    (∀ f : coverTests C.downstairs, ∀ᶠ δ in r,
      R.target (R.forward δ) f.val = (g (R.forward δ)).val (G.tests.classOf f.val) +
        ∑ i, (A i).target (h i (R.forward δ)) f.val) →
    (∀ u ∈ V, ∀ φ : coverTests C.upstairs, ∀ᶠ δ in r,
      R.star u δ φ.val = (s δ).val (S.tests.classOf φ.val) +
        ∑ i, (A i).star u (k i δ) φ.val) →
    ∀ᶠ δ in r, g (R.forward δ) = P (s δ)

#check Langlands.Stabilization.Local.Weighted.CentralCoverChart.GermRow
#check Langlands.Stabilization.Local.Weighted.CentralCoverChart.GermRow.realized
#check Langlands.Stabilization.Local.Weighted.CoverGermLaws
end Langlands.Stabilization.Local.Weighted
