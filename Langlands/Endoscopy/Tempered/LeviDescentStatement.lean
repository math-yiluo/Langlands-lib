import Langlands.BaseChange.ExternalTensorTwistedCharacter

/-! # Descent of a twisted endoscopic character identity to a twisted Levi -/

noncomputable section

namespace Langlands.Endoscopy.Tempered

open MeasureTheory HarmonicAnalysis BaseChange

universe u v uI uH uW w

/-- Finite linear combinations of tests, each related to an endoscopic test by `Tr`,
paired with the same linear combination of the values `S` of those endoscopic tests. -/
def CombinationMatch {G : Type u} [TopologicalSpace G] {Y : Type w}
    (Tr : SchwartzBruhat G → Y → Prop) (S : Y → ℂ) (f : SchwartzBruhat G) (z : ℂ) : Prop :=
  ∃ (n : ℕ) (c : Fin n → ℂ) (φ : Fin n → SchwartzBruhat G) (h : Fin n → Y),
    (∀ k, Tr (φ k) (h k)) ∧ f = ∑ k, c k • φ k ∧ ∑ k, c k * S (h k) = z

/-- Descent along a twisted Levi with factors `H i`. Assume three inputs: the trace of
`π(f) ∘ A` is the trace of the external tensor product of the `ρ i` with the tensor
endomorphism of the `B i` on `ct f` (twisted induction); a test `f` related by `Tr` to an
endoscopic test `h` has `ct f` expanding into product tests whose factors are related by
`Match i` to values `z l i` with `S h = ∑ l, ∏ i, z l i` (constant terms and stable
induction); and each `Match i` is exact for the trace of `ρ i (b) ∘ B i`. Then the value of
every related test is the twisted trace, the finite combinations `CombinationMatch Tr S` are
exact, and they are total when every test has a related endoscopic test. -/
def LeviDescentStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    {V : Type v} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ G V)
    (hπ : IsAdmissible π) (A : Module.End ℂ V)
    {ι : Type uI} [Fintype ι] [DecidableEq ι]
    {H : ι → Type uH} [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)]
    [∀ i, IsTopologicalGroup (H i)] [∀ i, SecondCountableTopology (H i)]
    [∀ i, T2Space (H i)] [∀ i, LocallyCompactSpace (H i)] [∀ i, TotallyDisconnectedSpace (H i)]
    [∀ i, MeasurableSpace (H i)] [∀ i, BorelSpace (H i)]
    (ν : ∀ i, Measure (H i)) [∀ i, (ν i).IsHaarMeasure]
    {W : ι → Type uW} [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
    (ρ : ∀ i, Representation ℂ (H i) (W i)) (hρ : ∀ i, IsAdmissible (ρ i))
    (B : ∀ i, Module.End ℂ (W i)) (Match : ∀ i, SchwartzBruhat (H i) → ℂ → Prop)
    (ct : SchwartzBruhat G → SchwartzBruhat (∀ i, H i))
    {Y : Type w} (Tr : SchwartzBruhat G → Y → Prop) (S : Y → ℂ),
    (∀ f, twistedDistribution μ π hπ A f =
      twistedDistribution (Measure.pi ν) (FiniteTensor.external ρ)
        (FiniteTensor.isAdmissible_external ρ hρ) (PiTensorProduct.map B) (ct f)) →
    (∀ f h, Tr f h → ∃ (n : ℕ) (a : Fin n → ∀ i, SchwartzBruhat (H i)) (z : Fin n → ι → ℂ),
      ct f = ∑ l, SchwartzBruhat.piTensor (a l) ∧ (∀ l i, Match i (a l i) (z l i)) ∧
      S h = ∑ l, ∏ i, z l i) →
    (∀ i b z, Match i b z → twistedDistribution (ν i) (ρ i) (hρ i) (B i) b = z) →
    (∀ f h, Tr f h → twistedDistribution μ π hπ A f = S h) ∧
    (∀ f z, CombinationMatch Tr S f z → twistedDistribution μ π hπ A f = z) ∧
    ((∀ f, ∃ h, Tr f h) → ∀ f, ∃ z, CombinationMatch Tr S f z)

end Langlands.Endoscopy.Tempered
