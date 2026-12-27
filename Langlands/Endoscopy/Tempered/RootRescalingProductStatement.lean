import Langlands.Endoscopy.Tempered.WeilTransferStatement

/-! # Finite products of root rescalings -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open HarmonicAnalysis

/-- Aggregate the signs of a finite family of orthogonal factors with possibly
different underlying groups, including the empty family. -/
def RootRescalingProductStatement : Prop :=
  ∀ {I : Type} [Fintype I] (X : I → Type) [∀ i, AddCommGroup (X i)]
    [∀ i, TopologicalSpace (X i)] [∀ i, IsTopologicalAddGroup (X i)]
    [∀ i, LocallyCompactSpace (X i)] [∀ i, SecondCountableTopology (X i)]
    [∀ i, T2Space (X i)] [∀ i, CompactOpenExhaustion (X i)]
    (f g : ∀ i, X i → ℂ) (a : I → ℤˣ), (∀ i, RootRescaling (f i) (g i) (a i)) →
      CompactOpenExhaustion (∀ i, X i) ∧
      RootRescaling (fun x : ∀ i, X i => ∏ i, f i (x i))
        (fun x : ∀ i, X i => ∏ i, g i (x i)) (∏ i, a i)

end Langlands.Endoscopy.Tempered
