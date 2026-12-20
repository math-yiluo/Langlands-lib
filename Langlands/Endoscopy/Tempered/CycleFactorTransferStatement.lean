import Langlands.Endoscopy.Tempered.LeviProductTransferStatement
import Langlands.Endoscopy.Tempered.CycleExtensionStatement
import Langlands.BaseChange.CyclicProductConvolution

noncomputable section

namespace Langlands.Endoscopy.Tempered

open MeasureTheory _root_.Topology HarmonicAnalysis BaseChange TraceFormula QuotientIntegration

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

universe b m d a l e g

section
variable {ι : Type b} [Fintype ι] [DecidableEq ι]
    {H : ι → Type m} [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)]
    [∀ i, IsTopologicalGroup (H i)] [∀ i, SecondCountableTopology (H i)]
    [∀ i, MeasurableSpace (H i)] [∀ i, BorelSpace (H i)]
    {Y : ι → Type e} [∀ i, Group (Y i)] [∀ i, TopologicalSpace (Y i)]
    [∀ i, IsTopologicalGroup (Y i)] [∀ i, SecondCountableTopology (Y i)]
    [∀ i, MeasurableSpace (Y i)] [∀ i, BorelSpace (Y i)]
    {Γ : ι → Type a} {ν : ∀ i, Measure (H i)} {η : ∀ i, H i →* H i}
    {κ : ∀ i, Measure (Y i)}

/-- Orbital comparison with one twisted factor, indexed by the rational
classes on the cycle. The matching test hypothesis is on the single group. -/
def HasSingleTransfer (O : LeviOrbitFamily.{b,m,d,a} Γ ν η)
    (E : LeviOrbitFamily.{b,e,l,a} Γ κ (fun i => MonoidHom.id (Y i))) (i : ι)
    {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) (θ : G →* G)
    (n : ℕ) (α : H i ≃ₜ* (Fin (n + 1) → G))
    (Single : SchwartzBruhat G → ℂ → Prop) (S : SchwartzBruhat (Y i) →ₗ[ℂ] ℂ) : Prop :=
  let β := fun γ r => (List.ofFn (α (O.point i γ r))).prod
  ∃ (shift : ∀ (x : H i) (j : Fin n), α (η i x) j.castSucc = α x j.succ)
    (wrap : ∀ x, α (η i x) (Fin.last n) = θ (α x 0))
    (Z : ∀ γ r, LeviOrbitMeasure μ θ (β γ r)) (Δ : Γ i → G → ℂ),
    MeasurePreserving α (ν i) (Measure.pi fun _ : Fin (n + 1) => μ) ∧
    (∀ γ r, (O.atPoint i γ r).center.IsHaarMeasure ∧ (Z γ r).center.IsHaarMeasure ∧
      MeasurePreserving (cyclicProductCentralizerEquiv α (η i) θ shift wrap (O.point i γ r))
        (O.atPoint i γ r).center (Z γ r).center ∧
      IsClosedEmbedding (twistedOrbitFunction θ (β γ r) id) ∧
      O.weight i γ r = Δ γ (β γ r)) ∧
    ∀ φ z, Single φ z → ∃ h : SchwartzBruhat (Y i),
      (∀ γ, (∑ r, Δ γ (β γ r) * twistedOrbitalIntegral θ (β γ r) (Z γ r).quotient φ) =
        E.factorSum i γ h) ∧ S h = z

end

/-- Descent from a matched single factor supplies the local test in the
product transfer identity for an arbitrary element of the cycle span. -/
def CycleFactorTransferStatement : Prop :=
  ∀ {ι : Type b} [Fintype ι] [DecidableEq ι]
    {H : ι → Type m} [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)]
    [∀ i, IsTopologicalGroup (H i)] [∀ i, SecondCountableTopology (H i)]
    [∀ i, MeasurableSpace (H i)] [∀ i, BorelSpace (H i)]
    {Y : ι → Type e} [∀ i, Group (Y i)] [∀ i, TopologicalSpace (Y i)]
    [∀ i, IsTopologicalGroup (Y i)] [∀ i, SecondCountableTopology (Y i)]
    [∀ i, MeasurableSpace (Y i)] [∀ i, BorelSpace (Y i)]
    {Γ : ι → Type a} {ν : ∀ i, Measure (H i)} {η : ∀ i, H i →* H i}
    {κ : ∀ i, Measure (Y i)} (O : LeviOrbitFamily.{b,m,d,a} Γ ν η)
    (E : LeviOrbitFamily.{b,e,l,a} Γ κ (fun i => MonoidHom.id (Y i))) (i : ι),
    Continuous (η i) →
  ∀ {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] (θ : G →* G),
    Continuous θ →
  ∀ (n : ℕ) (α : H i ≃ₜ* (Fin (n + 1) → G))
    (Single : SchwartzBruhat G → ℂ → Prop) (S : SchwartzBruhat (Y i) →ₗ[ℂ] ℂ),
    HasSingleTransfer O E i μ θ n α Single S →
    ∀ (f : SchwartzBruhat (H i)) (z : ℂ),
      CycleMatch μ n Single (Hecke.TestFunction.pullback α.symm.toHomeomorph f) z →
      ∃ h : SchwartzBruhat (Y i), (∀ γ, O.factorSum i γ f = E.factorSum i γ h) ∧ S h = z

end Langlands.Endoscopy.Tempered
