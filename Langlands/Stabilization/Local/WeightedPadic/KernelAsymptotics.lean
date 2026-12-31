import Langlands.Stabilization.Local.WeightedPadic.EllipticKernel
import Langlands.Endoscopy.SimultaneousTransfer.TowerIncidence
import Langlands.Analysis.Local.QuotientFiniteFiber

/-! # Spectral asymptotics for twisted kernels on pairs of tests -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry MeasureTheory Filter
open scoped CategoryTheory.MonObj Topology

namespace Langlands.Stabilization.Local.WeightedPadic.TraceCriterion
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer HarmonicAnalysis QuotientIntegration
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u

namespace KernelSpectrum

section Differences
variable {Λ : Type} [AddCommGroup Λ]

/-- Translation minus a scalar, acting on functions of the truncation parameter. -/
def diff (t : Λ) (a : ℂ) (p : Λ → ℂ) : Λ → ℂ := fun x => p (x + t) - a * p x

/-- Finite difference condition for the polynomial coefficient of frequency zero. -/
def PolynomialPart (p : Λ → ℂ) : Prop := ∀ t : Λ, ∃ n : ℕ, (diff t 1)^[n] p = 0

/-- A list of shifts that annihilates the nontrivial frequencies. -/
def eliminate (l : List (Λ × {a : ℂ // a ≠ 1})) (p : Λ → ℂ) : Λ → ℂ :=
  l.foldl (fun q b => diff b.1 b.2.val q) p

/-- Take the constant coefficient on each lattice, then let the mesh tend to zero.
The lattice at each mesh is parametrized by the same additive group. -/
def HasSpectralLimit (v : Λ) (J : ℕ → Λ → ℂ) (z : ℂ) : Prop :=
  ∃ c : ℕ → ℂ, Tendsto c atTop (𝓝 z) ∧ ∀ k, ∃ p r : Λ → ℂ,
    PolynomialPart p ∧ p 0 = c k ∧ (∃ l, eliminate l r = 0) ∧
    ∀ x : Λ, Tendsto (fun n : ℕ =>
      J k (x + n • v) - (p (x + n • v) + r (x + n • v))) atTop (𝓝 0)
end Differences

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] (X : SourceSpace F)

/-- Linear forms obtained by descent through proper twisted parabolics. -/
def properTerms : Submodule ℂ (Distribution (rationalPoints X.G)) :=
  Submodule.span ℂ {d | ∃ (N : SourceSpace F) (L : SourceLevi X N), L.L.IsProper ∧
    ∃ b : Distribution (rationalPoints N.G),
      d = b.comp (L.L.chart.constantTest X.D.ω X.D.continuous)}

/-- One compact family of spectral terms, with scalar coefficients absorbed into
its first factor. The descent formula singles out the unweighted second factor. -/
structure Block where
  T : Type
  [top : TopologicalSpace T]
  [t2 : T2Space T]
  [compact : CompactSpace T]
  [meas : MeasurableSpace T]
  [borel : BorelSpace T]
  dm : Measure T
  [finite : IsFiniteMeasure dm]
  M : SourceSpace F
  L : SourceLevi X M
  admissible : AdmissibleCharacter M
  τ : T → TemperedOmega.{u} M
  weight : T → Distribution (rationalPoints X.G)
  pair : T → SchwartzBruhat (rationalPoints X.G) → SchwartzBruhat (rationalPoints X.G) → ℂ
  continuous : ∀ h f, Continuous (fun t => pair t h f)
  split : ∀ t f, ∃ b ∈ properTerms X, ∀ h, pair t h f =
    star (weight t h) * (τ t).trace (L.L.chart.constantTest X.D.ω X.D.continuous f) + star (b h)

attribute [instance] Block.top Block.t2 Block.compact Block.meas Block.borel Block.finite

/-- Integrate with a cutoff on the quotient by a subgroup of the fixed centre. -/
def truncated {S : Subgroup (rationalPoints X.G)} (le : S ≤ fixedCenter X)
    (m : OrbitMeasure X.D.dg S) (h f : SchwartzBruhat (rationalPoints X.G))
    (κ : LeftQuotient S → ℂ) : ℂ :=
  ∫ q, κ q * (∫ y, ellipticKernel X h f (leftQuotientProjection le q) y ∂X.D.dg) ∂m.ν

end KernelSpectrum
open KernelSpectrum

/-- A form of the local spectral calculation with descent, for arbitrary test pairs. -/
def TruncatedSpectralFormula : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (X : SourceSpace F),
    AdmissibleCharacter X → ∃ (S : Subgroup (rationalPoints X.G)) (le : S ≤ fixedCenter X)
      (m : OrbitMeasure X.D.dg S), CompactSpace (LeftQuotient (S.subgroupOf (fixedCenter X))) ∧
      ∃ (Λ : Type) (_ : AddCommGroup Λ) (v : Λ) (κ : ℕ → Λ → LeftQuotient S → ℂ)
        (I : Type) (B : I → Block.{u} X),
        (∀ k x (C : Set (LeftQuotient (fixedCenter X))), IsCompact C →
          ∀ᶠ n : ℕ in atTop, ∀ q, leftQuotientProjection le q ∈ C → κ k (x + n • v) q = 1) ∧
        ∀ h, ∃ s : Finset I, ∀ f,
          (∀ i ∉ s, ∀ t, (B i).pair t h f = 0) ∧
          HasSpectralLimit v (fun k x => truncated X le m h f (κ k x))
            (∑ i ∈ s, ∫ t, (B i).pair t h f ∂(B i).dm)

/-- Elliptic specialization of the two-test spectral formula. -/
def KernelExpansionReduction : Prop :=
  TruncatedSpectralFormula.{u} → Induction.{u} → EllipticKernelExpansion.{u}

end Langlands.Stabilization.Local.WeightedPadic.TraceCriterion
