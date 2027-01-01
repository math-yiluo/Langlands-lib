import Langlands.Endoscopy.Generic.OrdinaryRows
import Langlands.Endoscopy.Generic.CompactFiber

/-! # Uniform contraction of a weighted group orbital sum -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open MeasureTheory HarmonicAnalysis TraceFormula QuotientIntegration Tempered BaseChange

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

universe g h x f i r

/-- A lift sees only twisted classes meeting the support, and preserves
proportionality of orbit functions in the chart. -/
def OrbitLift {G : Type g} [Group G] [TopologicalSpace G]
    {H : Type h} [Group H] [TopologicalSpace H] (θ : G →* G) (ι : H →* G)
    (V : Set H) (L : SchwartzBruhat H → SchwartzBruhat G) : Prop :=
  (∀ b, Function.support (L b) ⊆ {y | ∃ m ∈ Function.support b, IsTwistedConjugate ⊤ θ (ι m) y}) ∧
  ∀ m ∈ V, ∀ m' ∈ V, ∀ (b b' : SchwartzBruhat H) (a : ℂ),
    (∀ j, b' (j⁻¹ * m' * j) = a * b (j⁻¹ * m * j)) →
    ∀ k, L b' (twistedConj θ k (ι m')) = a * L b (twistedConj θ k (ι m))

/-- Match classes meeting two chart regions by square scaling and compare
weighted integrals by one centralizer volume for each paired term. -/
def RowContractionStatement : Prop :=
  ∀ {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] (θ : G →* G)
    {H : Type h} [Group H] [TopologicalSpace H] (ι : H →* G)
    (L : SchwartzBruhat H → SchwartzBruhat G)
    {F : Type f} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {X : Type x} [AddCommGroup X] [Module F X] [FiniteDimensional F X]
    [TopologicalSpace X] [IsModuleTopology F X] [MulAction H X] [SMulCommClass H F X]
    (e : OpenPartialHomeomorph X H) (U : Set X) (d : ℕ) (t : Fˣ)
    {I : Type i} (D : TwistedTransferDatum.{g,i,r} G θ I) (N : I → G → Prop)
    (i j : I) (c : ℂ),
    let a := dilationRadius t ^ d / (dilationRadius t ^ 2) ^ Module.finrank F X
    let g₀ := fun x => ι (e x)
    let g₁ := fun x => ι (e (t ^ 2 • x))
    let row := fun k b => ∑ r, D.factor k (D.rep k r) *
      twistedOrbitalIntegral θ (D.rep k r) (D.quotientMeasure (D.rep k r)) (L b)
    Continuous θ → D.IsNormalized μ → IsClassSystem θ N D.rep → OrbitLift θ ι e.target L →
    ConjugacyChart e → U ⊆ e.source → (∀ x ∈ U, t ^ 2 • x ∈ e.source) →
    (∀ x ∈ U, ∀ y ∈ U, ∀ k, twistedConj θ k (g₀ x) = g₀ y ↔ twistedConj θ k (g₁ x) = g₁ y) →
    (∀ x ∈ U, N i (g₀ x) ↔ N j (g₁ x)) →
    (∀ x ∈ U, ∀ r s p q,
      let y := D.rep i r
      let z := D.rep j s
      twistedConj θ p y = g₀ x → twistedConj θ q z = g₁ x →
      ∃ W : Set G,
        let v := (D.centralizerMeasure y).real {h | p⁻¹ * h.val * p ∈ W}
        let w := (D.centralizerMeasure z).real {h | q⁻¹ * h.val * q ∈ W}
        w ≠ 0 ∧ D.factor j z * a * (v : ℂ) = c * D.factor i y * (w : ℂ)) →
    ∀ (φ : SchwartzBruhat X) b b', Function.support φ ⊆ U →
      InChart e φ b → InChart e (regularDilation d t φ) b' →
      row j b' = c * row i b

end Langlands.Endoscopy.Generic

#check Langlands.Endoscopy.Generic.RowContractionStatement
