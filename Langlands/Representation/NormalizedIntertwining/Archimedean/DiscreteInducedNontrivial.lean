import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviComplexStandard
import Langlands.Representation.Archimedean.RealStandardNontrivialProof
import Langlands.Representation.Archimedean.ComplexStandardNontrivialProof

/-!
# Nontriviality of induction from archimedean discrete series

For `GL_N(ℝ)` and `GL_N(ℂ)`, induction from irreducible admissible blocks with singleton
Langlands parameters has nonzero compact-finite vectors at every complex parameter. The Levi
standard-module equivalences identify the induction with a standard module of the twisted
parameters, and the standard-module nontriviality theorems apply. In particular this holds
for families of discrete-series blocks in the respective archimedean parameter systems.
-/

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.LocalFactor.Archimedean LeviTensor

set_option autoImplicit false

variable {N : ℕ} {B : BlockShape N}

/-- Induction from irreducible admissible blocks in the discrete series of `S` has a nonzero
compact-finite vector at every complex parameter. -/
def DiscreteInducedNontrivialFor (F : Type) [RCLike F] [MeasurableSpace F]
    (S : ParameterSystem F) : Prop :=
  ∀ (N : ℕ) (B : BlockShape N) (δ : Blocks F B) (s : Fin B.length → ℂ),
    (∀ i, (δ i).IsIrreducibleAdmissible) →
    (∀ i, ∃ t, IsDiscreteSeriesBlock S (δ i) t) →
    Nontrivial (inducedKFinite δ s)

/-- Induction from real irreducible admissible blocks with singleton Langlands parameters
has a nonzero `O(N)`-finite vector. -/
theorem real_inducedKFinite_nontrivial_of_singleton (δ : Blocks ℝ B) (s : Fin B.length → ℂ)
    (x : Fin B.length → RealBlock) (hδ : ∀ i, (δ i).IsIrreducibleAdmissible)
    (hx : ∀ i, IsRealLanglandsParameter (δ i) [x i]) :
    Nontrivial (inducedKFinite δ s) := by
  have hrank : ∀ i, (x i).rank = B.size i := fun i =>
    (RealCartanBlockLayout.realRank_singleton (x i)).symm.trans (hx i).1
  obtain ⟨e, _⟩ := exists_realInducedEquiv δ s x hδ hx _ rfl
  exact e.toEquiv.nontrivial_congr.mp
    (realStandardNontrivial N (realTwistedList x s) (realRank_twistedList x s hrank))

/-- Induction from complex irreducible admissible blocks with singleton Langlands parameters
has a nonzero `U(N)`-finite vector. -/
theorem complex_inducedKFinite_nontrivial_of_singleton (δ : Blocks ℂ B)
    (s : Fin B.length → ℂ) (x : Fin B.length → ComplexCharacterData)
    (hδ : ∀ i, (δ i).IsIrreducibleAdmissible)
    (hx : ∀ i, IsComplexLanglandsParameter (δ i) [x i]) :
    Nontrivial (inducedKFinite δ s) := by
  have hsize : ∀ i, B.size i = 1 := fun i => (hx i).1.symm
  obtain ⟨e, _⟩ := exists_complexInducedEquiv δ s x hδ hx _ rfl
  exact e.toEquiv.nontrivial_congr.mp
    (complexStandardNontrivial N (complexTwistedList x s) (length_complexTwistedList x s hsize))

/-- Real induction from discrete-series blocks has nonzero compact-finite vectors. -/
theorem real_discreteInducedNontrivial : DiscreteInducedNontrivialFor ℝ realParameterSystem := by
  intro N B δ s hδ hdisc
  choose t x hx _ _ using hdisc
  exact real_inducedKFinite_nontrivial_of_singleton δ s x hδ hx

/-- Complex induction from discrete-series blocks has nonzero compact-finite vectors. -/
theorem complex_discreteInducedNontrivial :
    DiscreteInducedNontrivialFor ℂ complexParameterSystem := by
  intro N B δ s hδ hdisc
  choose t x hx _ _ using hdisc
  exact complex_inducedKFinite_nontrivial_of_singleton δ s x hδ hx

end Langlands.NormalizedIntertwining.Archimedean
