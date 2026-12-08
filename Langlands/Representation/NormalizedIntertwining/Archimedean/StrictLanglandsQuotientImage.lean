import Langlands.Representation.NormalizedIntertwining.Archimedean.LanglandsQuotientImageReductionProof
import Langlands.Representation.NormalizedIntertwining.Archimedean.ReverseInducedKernelProof
import Langlands.Representation.NormalizedIntertwining.Archimedean.TemperedLengthAdditiveHolomorphy
import Langlands.Representation.NormalizedIntertwining.Archimedean.TemperedSingletonStrict

/-!
# The Langlands quotient for strictly decreasing exponents

The segment exponents are strictly decreasing. On this locus the image
assertion follows from closed-cone holomorphy, strict-cone nonvanishing,
and the kernel theorem for the reversed induction.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.LocalFactor.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The strict-order case of `LanglandsQuotientImageFor`. -/
def StrictLanglandsQuotientImageFor (F : Type) [RCLike F] [MeasurableSpace F]
    (S : ParameterSystem F) : Prop :=
  ∀ (a : Fˣ) (N : ℕ) (B : BlockShape N) (δ : Blocks F B),
    (∀ i, (δ i).IsIrreducibleAdmissible ∧ ∃ t, IsDiscreteSeriesBlock S (δ i) t) →
    ∀ s : Fin B.length → ℂ, StrictAnti (fun i => (s i).re) →
      IsNormalizedHolomorphicAt S a Fin.revPerm δ s ∧
        ∀ A, IsNormalizedValue S a Fin.revPerm δ s A →
          IsGKSubmodule (inducedRep δ s) (inducedLie δ s) (LinearMap.ker A.1) ∧
            LinearMap.ker A.1 ≠ ⊤ ∧
            ∀ W : Submodule ℂ (inducedKFinite δ s),
              IsGKSubmodule (inducedRep δ s) (inducedLie δ s) W → W ≠ ⊤ →
                W ≤ LinearMap.ker A.1

/-- The strict-order case of the Langlands quotient image assertion over both
archimedean fields. -/
def StrictLanglandsQuotientImageStatement : Prop :=
  StrictLanglandsQuotientImageFor ℝ realParameterSystem ∧
    StrictLanglandsQuotientImageFor ℂ complexParameterSystem

variable {F : Type} [RCLike F] [MeasurableSpace F] {S : ParameterSystem F}

private theorem strictLanglandsQuotientImageFor_of
    (hH : ∀ (a : Fˣ) (N : ℕ) (B : BlockShape N) (δ : Blocks F B),
      (∀ i, (δ i).IsIrreducibleAdmissible ∧ ∃ t, IsDiscreteSeriesBlock S (δ i) t) →
        NormalizedHolomorphicOnReorderings S a δ)
    (hN : ∀ (a : Fˣ) (N : ℕ) (B : BlockShape N) (δ : Blocks F B),
      (∀ i, (δ i).IsIrreducibleAdmissible ∧ ∃ t, IsDiscreteSeriesBlock S (δ i) t) →
      ∀ (σ : Equiv.Perm (Fin B.length)) (s : Fin B.length → ℂ),
        (∀ ij ∈ permutationInversions B.length σ, 0 < (s ij.1 - s ij.2).re) →
        ∀ A, IsNormalizedValue S a σ δ s A → A ≠ 0)
    (hK : ReverseInducedKernelFor F S) : StrictLanglandsQuotientImageFor F S := by
  intro a N B δ hδ s hs
  have hpos : ∀ ij ∈ permutationInversions B.length Fin.revPerm, 0 < (s ij.1 - s ij.2).re := by
    intro ij hij
    simp only [permutationInversions, Finset.mem_filter, Finset.mem_univ, true_and] at hij
    rw [Complex.sub_re]
    exact sub_pos.mpr (hs hij.1)
  refine ⟨hH a N B δ hδ 1 Fin.revPerm s (revPerm_inversion_nonneg hs.antitone),
    fun A hA => ⟨isGKSubmodule_ker A, fun htop => hN a N B δ hδ Fin.revPerm s hpos A hA ?_,
      fun W hW hWne => hK N B δ hδ s hs.antitone A W hW hWne⟩⟩
  exact Subtype.ext (LinearMap.ker_eq_top.mp htop)

/-- The longest normalized intertwiner realizes the Langlands quotient on the
strictly ordered locus over `ℝ` and `ℂ`. -/
theorem strictLanglandsQuotientImage : StrictLanglandsQuotientImageStatement := by
  refine ⟨strictLanglandsQuotientImageFor_of realDiscreteSeriesClosedConeHolomorphy
    realDiscreteStrictNonvanishing reverseInducedKernel.1,
    strictLanglandsQuotientImageFor_of complexDiscreteSeriesClosedConeHolomorphy
      ?_ reverseInducedKernel.2⟩
  intro a N B δ hδ σ s hs A hA
  obtain ⟨U, hU, hstrict⟩ := complex_discreteStrictUnnormalizedNonvanishing a δ hδ σ
  obtain ⟨hUs, hUne⟩ := hstrict s hs
  refine normalizedValue_ne_zero_of_unnormalized (complexPairEpsilon_differentiable a)
    ?_ hU hUs hUne A hA
  intro ds hds
  have htemp (i : Fin B.length) : IsTemperedBlock complexParameterSystem (δ i) :=
    isTemperedBlock_of_isDiscreteSeriesBlock (fun _ hx => hx) (hδ i).2.choose_spec
  have ht := complexBlockParameters_tempered (fun i => (hδ i).1) htemp hds
  exact (complexNormalizingFactors_ne_zero_of_tempered σ ds s ht.2).2 hs a

end Langlands.NormalizedIntertwining.Archimedean
