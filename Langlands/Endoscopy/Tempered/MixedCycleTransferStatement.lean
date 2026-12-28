import Langlands.Endoscopy.Tempered.CycleFactorTransferStatement
import Langlands.Endoscopy.Classification.LocalPackets

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification HarmonicAnalysis MeasureTheory
universe b g e a d l k j

/-- A single transfer in each signed cycle yields simultaneous orbital and character
matching for every test on the original product of general linear groups. -/
def MixedCycleTransferStatement : Prop :=
  ∀ {ι : Type b} [Fintype ι] [DecidableEq ι]
    {G : ι → Type g} [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
    [∀ i, IsTopologicalGroup (G i)] [∀ i, SecondCountableTopology (G i)]
    [∀ i, T2Space (G i)] [∀ i, LocallyCompactSpace (G i)]
    [∀ i, TotallyDisconnectedSpace (G i)] [∀ i, MeasurableSpace (G i)] [∀ i, BorelSpace (G i)]
    (μ : ∀ i, Measure (G i)) [∀ i, (μ i).IsHaarMeasure]
    (θ : ∀ i, G i →* G i), (∀ i, Continuous (θ i)) →
  ∀ (m : ι → ℕ) (Y : ι → LocalGroup.{e}) [∀ i, SecondCountableTopology (Y i).X]
    {Γ : ι → Type a},
    let X := fun i => Fin (m i + 1) → G i
    let ν := fun i => Measure.pi (fun _ : Fin (m i + 1) => μ i)
    ∀ {η : ∀ i, X i →* X i}, (∀ i, Continuous (η i)) →
    ∀ (O : LeviOrbitFamily.{b,g,d,a} Γ ν η)
      (E : LeviOrbitFamily.{b,e,l,a} Γ (fun i => (Y i).haar) (fun i => MonoidHom.id (Y i).X))
      (Single : ∀ i, SchwartzBruhat (G i) → ℂ → Prop) (S : ∀ i, Distribution (Y i).X),
      (∀ i, HasSingleTransfer O E i (μ i) (θ i) (m i) (ContinuousMulEquiv.refl _)
        (Single i) (S i)) →
      let Match := fun i => CycleMatch (μ i) (m i) (Single i)
      (∀ i f, ∃ z, Match i f z) →
      ∀ (H : LocalGroup.{k}) (J : LocalGroup.{j}) (α : H.X ≃ₜ* (∀ i, X i))
        (β : J.X ≃ₜ* (∀ i, (Y i).X)) (Φ : Distribution H.X) (stable : Distribution J.X),
        (∀ (f : ∀ i, SchwartzBruhat (X i)) (z : ι → ℂ), (∀ i, Match i (f i) (z i)) →
          Φ (Hecke.TestFunction.pullback α.toHomeomorph (SchwartzBruhat.piTensor f)) = ∏ i, z i) →
        (∀ h : ∀ i, SchwartzBruhat (Y i).X,
          stable (Hecke.TestFunction.pullback β.toHomeomorph (SchwartzBruhat.piTensor h)) =
            ∏ i, S i (h i)) →
        ∃ (O' : (∀ i, Γ i) → Distribution H.X) (E' : (∀ i, Γ i) → Distribution J.X),
          (∀ γ f, O' γ f = O.productSum γ (Hecke.TestFunction.pullback α.symm.toHomeomorph f)) ∧
          (∀ γ h, E' γ h = E.productSum γ (Hecke.TestFunction.pullback β.symm.toHomeomorph h)) ∧
          ∀ f, ∃ h, Φ f = stable h ∧ ∀ γ, O' γ f = E' γ h

end Langlands.Endoscopy.Tempered
