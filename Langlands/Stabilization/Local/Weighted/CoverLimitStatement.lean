import Langlands.Stabilization.Local.Weighted.CoverPerturbedStatement

/-! # Central covering and the limit of the modified weighted orbital integrals -/

noncomputable section
open Classical MeasureTheory Filter Topology
open scoped CategoryTheory.MonObj
namespace Langlands.Stabilization.Local.Weighted
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer TraceFormula.Local
open QuotientIntegration HarmonicAnalysis GMFamily Twisted
open Endoscopy.Weighted.LogGerm (Torus)
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace twistedPointTotallyDisconnected

universe w

namespace CentralCoverChart

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G S M N : SourceSpace F}

/-- The real root data for a single Levi coefficient in a common Euclidean
realization. Only nonzero restricted roots contribute. -/
structure RootParameters where
  E : Type w
  [norm : NormedAddCommGroup E]
  [inner : InnerProductSpace ℝ E]
  [finite : FiniteDimensional ℝ E]
  R : Finset E
  a : Submodule ℝ E
  l : Submodule ℝ E
  values : ↥((restrictedRoots a R).erase 0) → a × ℝ

/-- Keep the projected vector and real root base on the nonzero restrictions. -/
def rootParameters {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (R : Finset E) (a l : Submodule ℝ E)
    (ρ : a → a) (b : a → ℝ) : RootParameters.{w} where
  E := E
  R := R
  a := a
  l := l
  values := fun α => (ρ α.val, b α.val)

variable {L : SourceLevi G M} {p : rationalPoints M.G} (A : PointPerturbation.{w} L p)
  (Q : ArthurCorrection A.jordan A.R A.a)

/-- Data at one point of the split parameter torus and one Levi index. -/
def movingRoots (t : Torus F A.T) (l : leviSpaces A.R A.a) : RootParameters.{w} :=
  rootParameters A.R A.a l.val
    (modifiedRho (A.jordan.extensionLevi Q.K) Q.roots Q.U Q.tests
      (A.jordan.extensionUnipotent Q.K) A.a)
    (perturbationBase A.a F A.D.χ t)

/-- The coefficient of the modified family in II.1.5. -/
def movingCoefficient (t : Torus F A.T) (l : leviSpaces A.R A.a) : ℂ :=
  leviCorrection A.R A.a l.val (A.modifiedFamily Q t)

end CentralCoverChart
open CentralCoverChart

/-- Passage to the limit in MW III.3.3, using the same Euclidean realization
of roots and Levi spaces for each pair of corresponding summands. -/
def CoverLimitLaws : Prop :=
  (∀ {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      (R : Finset E) (a l : Submodule ℝ E) (ρ τ : a → a) (b d : a → ℝ),
    (∀ α ∈ (restrictedRoots a R).erase 0, ρ α = τ α ∧ b α = d α) →
    rootParameters R a l ρ b = rootParameters R a l τ d ∧
    leviCorrection R a l (correctionFamily a ρ b) = leviCorrection R a l (correctionFamily a τ d)) ∧
  (ArthurTermsStatement.{w} →
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {G S M N : SourceSpace F}
    (C : CentralCoverChart G S) (D : CentralCoverChart M N)
    (L : SourceLevi G M) (K : SourceLevi S N), C.LeviPassage D L K → C.fullImage.Normal →
    (∀ y ∈ C.upstairs, ∀ x, x⁻¹ * y * x ∈ C.upstairs) →
    ∀ (U : Finset (rationalPoints M.G)), D.Representatives U →
    ∀ (p : rationalPoints N.G) (A : PointPerturbation.{w} L (D.proj p))
      (K' : rationalPoints M.G → SourceLevi S N) (B : ∀ u, PointPerturbation.{w} (K' u) p)
      (j : ∀ u, leviSpaces A.R A.a ≃ leviSpaces (B u).R (B u).a),
    A.D.HasAdjointWeights → D.Z ≤ neutralPoints A.C.i →
    C.CommonSheets L U (A.D.stabilizer A.C) A.measure.ν
      (fun u => (B u).D.stabilizer (B u).C) (fun u => (B u).measure.ν) →
    (∀ u ∈ U, (K' u).L.chart.j = K.L.chart.j ∧ C.LeviHeights A (B u) u (j u)) →
    ∀ (f : SchwartzBruhat (rationalPoints G.G))
      (φ : rationalPoints M.G → SchwartzBruhat (rationalPoints S.G)),
    (∀ u ∈ U, ∀ y ∈ C.upstairs, φ u y = f ((L.L.chart.i u)⁻¹ * C.proj y * L.L.chart.i u)) →
    ∀ (Q : ArthurCorrection A.jordan A.R A.a)
      (Z : ∀ u, ArthurCorrection (B u).jordan (B u).R (B u).a)
      {X : Type} (r : Filter X) [r.NeBot] (t : X → Torus F A.T)
      (s : ∀ u, X → Torus F (B u).T),
    Tendsto t r (𝓝[A.directions] 1) →
    (∀ u ∈ U, Tendsto (s u) r (𝓝[(B u).directions] 1)) →
    (∀ᶠ x in r, ∀ u ∈ U, D.MovingPoint A (B u) (t x) (s u x) ∧
      ∀ l, movingRoots A Q (t x) l = movingRoots (B u) (Z u) (s u x) (j u l)) →
    let c := (D.doubleCount (neutralPoints A.C.i) : ℂ)⁻¹
    let v := fun u => (G.D.ω (L.L.chart.i u) : ℂ)
    (∀ᶠ x in r, c * A.sum (movingCoefficient A Q) f (t x) = (U.card : ℂ)⁻¹ *
      ∑ u ∈ U, v u * (B u).sum (movingCoefficient (B u) (Z u)) (φ u) (s u x)) ∧
    (A.Converges Q → (∀ u ∈ U, (B u).Converges (Z u)) →
      c * A.modifiedValue Q f = (U.card : ℂ)⁻¹ *
        ∑ u ∈ U, v u * (B u).modifiedValue (Z u) (φ u)))

#check Langlands.Stabilization.Local.Weighted.CentralCoverChart.movingRoots
#check Langlands.Stabilization.Local.Weighted.CentralCoverChart.movingCoefficient
#check Langlands.Stabilization.Local.Weighted.CoverLimitLaws
end Langlands.Stabilization.Local.Weighted
