import Langlands.Stabilization.Local.Weighted.GeometricSystem
import Langlands.Stabilization.Local.TwistedRows

/-! # Height support for translated rows and the integrals with a system -/

noncomputable section
open Classical Filter Topology
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.Weighted

open GroupScheme Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer Twisted
open GMFamily Endoscopy.Weighted Endoscopy.Weighted.LogGerm PerturbedRows HarmonicAnalysis
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] twistedPointTotallyDisconnected

universe w v

/-- The spectral maps for the original row respect the ambient height. -/
def InvariantInputs.SpectralHeight {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {X M : SourceSpace F} {L : SourceLevi X M}
    (I : InvariantInputs L) : Prop :=
  ∀ k, (Twisted.chart (I.levis k).Y).AlmostHeight (Twisted.chart X)
    (leviHeight (I.levis k).upper.L) (I.φ k)

/-- II.1.7(1) and its II.1.9 variant, including support for geometric inputs. -/
def SystemHeightLaws : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F],
    (∀ {X M : SourceSpace F} {L : SourceLevi X M} (G : PerturbationSystem.{w} L),
      G.FiniteDescent → G.I.SpectralHeight → ∀ p,
      let B := G.B p
      let C := twistedHeight X.α
      (∀ b f, ∀ᶠ t in G.approach p, ∀ l,
        (B.ambient l).row (B.translated l t) (X.tests.classOf (C.compactCut b f)) =
          b (C.height (L.L.chart.j p)) * (B.ambient l).row (B.translated l t) (X.tests.classOf f)) ∧
      PointHeight G.I (G.d p) p) ∧
    ∀ {Λ : Type} [SemilatticeInf Λ] [OrderTop Λ] [OrderBot Λ] [Fintype Λ]
      {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      {Y : Λ → SourceSpace F} (H : SystemIntervals.{w,v} Y E),
      H.Compatible → H.g.I.SpectralHeight →
      let C := twistedHeight (Y ⊥).α
      let y := fun p => C.height (((H.D ⊥).lower ⊥).L.chart.j p)
      (∀ p b f, H.comparison p ((Y ⊥).tests.classOf (C.compactCut b f)) =
        b (y p) * H.comparison p ((Y ⊥).tests.classOf f)) ∧
      ∀ {N : Type} [PartialOrder N] [Fintype N] {G : N → SourceSpace F}
        {L : ∀ i, SourceLevi (G i) (Y ⊤)} {A : PointFamily.{w} L} (P : PointMeasures A),
        (∀ p, H.g.d p = P.generator p) → (∀ g, ‖((Y ⊤).D.ω g : ℂ)‖ = 1) →
        (∀ p, FiniteOrbits (rationalTwist (Y ⊤).α) (closure (pointOrbit (Y ⊤) p))) →
        H.ClassInvariant → ∀ (δ : sourceGeom (Y ⊤)) O, Carried (M := Y ⊤) δ O →
        let I := H.systemIntegral P δ
        (∀ (b : HeightImage (Y ⊥).α → ℂ) z, (∀ p ∈ O, b (y p) = z) → ∀ f,
          I ((Y ⊥).tests.classOf (C.compactCut b f)) = z * I ((Y ⊥).tests.classOf f)) ∧
        ∀ f : SchwartzBruhat (rationalPoints (Y ⊥).G), (∀ x, C.height x ∈ y '' O → f x = 0) →
          I ((Y ⊥).tests.classOf f) = 0

end Langlands.Stabilization.Local.Weighted

#check Langlands.Stabilization.Local.Weighted.InvariantInputs.SpectralHeight
#check Langlands.Stabilization.Local.Weighted.SystemHeightLaws
