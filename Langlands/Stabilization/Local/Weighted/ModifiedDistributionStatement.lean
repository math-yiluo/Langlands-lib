import Langlands.Stabilization.Local.Weighted.ModifiedDistribution

/-! # The modified distribution at a source point and its extension by height -/

noncomputable section
open Filter Topology Classical MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.Weighted

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer TraceFormula.Local
open GMFamily HarmonicAnalysis Twisted
open Endoscopy.Weighted.LogGerm (Torus)
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace twistedPointTotallyDisconnected

universe w

def ModifiedDistributionLaws : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
    {L : SourceLevi X M} {p : rationalPoints M.G} (A : PointPerturbation.{w} L p)
    (Q : ArthurCorrection A.jordan A.R A.a)
    (B : ∀ S, PerturbationFace A.D A.jordan A.C A.measure X.D.ω S)
    (hω : Continuous (fun g => (X.D.ω g : ℂ))) (ρ : A.E → A.E),
    let H := twistedHeight X.α
    let y := H.height (L.L.chart.j p)
    let U := (restrictedRoots A.a A.R).erase 0
    let l := 𝓝[A.directions] (1 : Torus F A.T)
    let W := modifiedSum A.D A.jordan Q A.C A.measure X.D.ω ρ
    let K := modifiedJ A.D A.jordan Q A.C A.measure X.D.ω ρ
    let σ := projectedRho A.a Q.roots ρ
    let σ₀ := projectedRho A.a (indivisibleRoots Q.roots) (fun β => Q.rho β • Q.coroot β)
    FaceHeights A B →
    (∀ α ∈ U, ∃ r : ℝ, σ α = r • α) →
    (∀ α ∈ U, ∃ r : ℝ, σ₀ α = r • α) →
    (∀ S : faces A.R A.a, ∀ α ∈ restrictedRoots A.a (leviRoots A.R S.val), α ≠ 0 →
      let D := (B S).correction
      projectedRho A.a (indivisibleRoots D.roots) (fun β => D.rho β • D.coroot β) α = σ₀ α) →
    (∀ α ∈ U, A.D.χ α ≠ 0) →
    IndivisibleSystem Q.roots (indivisibleRoots Q.roots) → HasArthurSums A.D A.jordan Q ρ →
    (∀ α ∈ indivisibleRoots U, ∀ n : ℕ, 0 < n → n • α ∈ U → A.D.χ (n • α) = n • A.D.χ α) →
    (∀ f : SchwartzBruhat (rationalPoints X.G), ∀ᶠ t in l,
      (∀ L, Integrable (A.D.density X.D.ω A.C f t L) A.measure.ν) ∧
      ∀ S, (B S).Compatible t ∧ ∀ K, Integrable ((B S).density f t K) A.measure.ν) →
    ∀ (r : Torus F A.T → ℝ) (s : ℝ), 0 < s → Tendsto r l (𝓝 0) → (∀ᶠ t in l, 0 ≤ r t) →
    (∀ (f : X.tests.Test) (S : faces A.R A.a), ∃ c : ℝ, 0 < c ∧
      ∀ᶠ t in 𝓝[offRootWalls (leviRoots A.R S.val) A.a F (B S).D.χ] 1,
        ‖(B S).integral hω f - (B S).sum hω f t‖ ≤ c * r t ^ s) →
    (∀ f, Tendsto (W f) l (𝓝 (K f)) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ t in l, ‖K f - W f t‖ ≤ c * r t ^ s) ∧
    (∃! J : Distribution (rationalPoints X.G),
      (∀ f, J f = K f) ∧ (∀ b f, J (H.compactCut b f) = b y * J f) ∧
      ∃! T : H.ac →ₗ[ℂ] ℂ,
        (∀ f, T (H.includeTest f) = J f) ∧
        (∀ f, T f = T (H.includeTest (H.slice y f))) ∧
        ∀ f, T f = modifiedAlmostJ A.D A.jordan Q A.C A.measure X.D.ω ρ f) ∧
    (ρ = splitAt A.D A.jordan Q → A.Converges Q ∧ ∀ f, A.modifiedValue Q f = K f)

end Langlands.Stabilization.Local.Weighted

#check Langlands.Stabilization.Local.Weighted.ModifiedDistributionLaws
