import Langlands.Endoscopy.Tempered.RationalOrbitalStatement

noncomputable section
namespace Langlands.Endoscopy.Tempered

open MeasureTheory MeasureTheory.Measure TraceFormula QuotientIntegration HarmonicAnalysis Topology
open scoped Classical

universe b m a d g k r j

attribute [local instance high] quotientMeasurable
attribute [local instance] quotientBorel

variable {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G]

/-- The weighted full rational orbital sum at a fixed matching parameter. -/
structure FullOrbitForm (ν : Measure G) (θ : G →* G) where
  R : Type r
  [fin : Fintype R]
  point : R → G
  weight : R → ℂ
  atPoint : ∀ r, LeviOrbitMeasure ν θ (point r)

attribute [instance] FullOrbitForm.fin

def FullOrbitForm.value {ν : Measure G} {θ : G →* G}
    (D : FullOrbitForm.{g,r} ν θ) (f : SchwartzBruhat G) : ℂ :=
  ∑ r, D.weight r * twistedOrbitalIntegral θ (D.point r) (D.atPoint r).quotient f

variable {ι : Type b} [Fintype ι] [DecidableEq ι]
    {H : ι → Type m} [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)]
    [∀ i, IsTopologicalGroup (H i)] [∀ i, SecondCountableTopology (H i)]
    [∀ i, MeasurableSpace (H i)] [∀ i, BorelSpace (H i)]
    {Γ : ι → Type a} {μ : ∀ i, Measure (H i)} {σ : ∀ i, H i →* H i}
    {ν : Measure G} {θ : G →* G} {K : Type k}

/-- Connected product summands over a finite list of stable parameters. -/
abbrev LeviOrbitFamily.Rows (O : LeviOrbitFamily.{b,m,d,a} Γ μ σ)
    (γ : K → ∀ i, Γ i) := Σ l : K, ∀ i, O.R i (γ l i)

/-- Assign each connected row to one of `n` copies of a full class.
Each fiber is an actual rational decomposition of that class. -/
structure RationalProductCover (O : LeviOrbitFamily.{b,m,d,a} Γ μ σ)
    (D : FullOrbitForm.{g,r} ν θ) (e : (∀ i, H i) →* G)
    (γ : K → ∀ i, Γ i) (w : K → ℂ) (n : ℕ) where
  closed : IsClosedEmbedding e
  haar : Measure.pi μ = ν.comap e
  small : Continuous (piTwist σ)
  full : Continuous θ
  twist : ∀ x, θ (e x) = e (piTwist σ x)
  tag : O.Rows γ → D.R × Fin n
  weights : ∀ x, D.weight (tag x).1 = w x.1 * ∏ i, O.weight i (γ x.1 i) (x.2 i)
  fiber : ∀ y : D.R × Fin n, RationalOrbitData.{max b m,g,max b d k,j} e (D.atPoint y.1)
    (fun x : {x // tag x = y} => fun i => O.point i (γ x.val.1 i) (x.val.2 i))
    (fun x => O.atTuple (γ x.val.1) x.val.2)

/-- A linear functional on the connected stable orbital values. -/
def orbitAverage [Fintype K] (γ : K → ∀ i, Γ i) (w : K → ℂ) :
    ((∀ i, Γ i) → ℂ) →ₗ[ℂ] ℂ :=
  ∑ l, w l • LinearMap.proj (γ l)

/-- Full weighted orbital sums are distributions supported on the embedded
subgroup. Their multiplicity on connected tests is the covering degree. -/
def FullOrbitSumStatement : Prop :=
  ∀ {ι : Type b} [Fintype ι] [DecidableEq ι]
    {H : ι → Type m} [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)]
    [∀ i, IsTopologicalGroup (H i)] [∀ i, SecondCountableTopology (H i)]
    [∀ i, T2Space (H i)] [∀ i, LocallyCompactSpace (H i)]
    [∀ i, MeasurableSpace (H i)] [∀ i, BorelSpace (H i)]
    {Γ : ι → Type a} {μ : ∀ i, Measure (H i)} {σ : ∀ i, H i →* H i}
    (O : LeviOrbitFamily.{b,m,d,a} Γ μ σ)
    {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {ν : Measure G} [ν.IsHaarMeasure] {θ : G →* G}
    (D : FullOrbitForm.{g,r} ν θ) (e : (∀ i, H i) →* G)
    {K : Type k} [Fintype K] (γ : K → ∀ i, Γ i) (w : K → ℂ) (n : ℕ), 0 < n →
    RationalProductCover.{b,m,a,d,g,k,r,j} O D e γ w n →
    ∃ A : Distribution G, (∀ f, A f = D.value f) ∧
      (∀ f h : SchwartzBruhat G, (∀ x, f (e x) = h (e x)) → A f = A h) ∧
      ∀ (f : SchwartzBruhat G) (h : SchwartzBruhat (∀ i, H i)),
        (∀ x, f (e x) = h x) →
        (n : ℂ) * A f = orbitAverage γ w (fun y => O.productSum y h)

end Langlands.Endoscopy.Tempered
