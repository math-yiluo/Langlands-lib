import Langlands.Automorphic.Unramified.CyclicCuspidalFiberStatement
import Langlands.Global.Arithmetic.CyclicNormKernelCharacterProof

/-! # Cardinality of a common weak base change fibre -/

namespace Langlands.Automorphic.Unramified

open Langlands.Global Langlands.Unramified

universe uF uE uV uJ

/-- Given the cyclic cuspidal fibre theorem, distinct lower cuspidal classes
whose attached spectra have one common upper spectrum are indexed by at most
the degree of the cyclic extension. -/
def CyclicCuspidalFiberCardinalityStatement : Prop :=
  CyclicCuspidalFiberStatement.{uF, uE, uV, uV} →
  ∀ (F : Type uF) (E : Type uE) [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [IsGalois F E] [IsCyclic (E ≃ₐ[F] E)] [CompactSpace (AdeleQuotient F)]
    (r : ℕ) (a : SpectralSystem (FinitePlace E) (r + 1))
    (J : Type uJ) (c : J → CuspidalOperatorRealization.IsoClass F r)
    (s : J → SpectralSystem (FinitePlace F) (r + 1)),
    Function.Injective c →
    (∀ j, CuspidalOperatorRealization.IsoClass.HasSpectralSystem.{uF, uV} (c j) (s j)) →
    (∀ j, a.IsArithmeticWeakBaseChangeOf (s j)) →
    Nonempty (J ↪ Fin (Module.finrank F E))

/-- The norm-kernel character enumerates the possible twists of any one class
in the fibre. A given twist cannot supply two different classes. -/
theorem cyclicCuspidalFiberCardinality :
    CyclicCuspidalFiberCardinalityStatement.{uF, uE, uV, uJ} := by
  classical
  intro hFiber F E _ _ _ _ _ _ _ _ r a J c s hc hs hbc
  rcases isEmpty_or_nonempty J with hJ | hJ
  · exact ⟨Function.Embedding.ofIsEmpty⟩
  obtain ⟨j₀⟩ := hJ
  obtain ⟨η, hη⟩ := (HeckeCharacter.cyclicNormKernelCharacter F E).1
  have hpow := ((HeckeCharacter.cyclicNormKernelCharacter F E).2 η hη).2
  have htwist (j : J) : ∃ k : Fin (Module.finrank F E),
      (c j₀).IsFiniteOrderDeterminantTwist (η ^ (k : ℕ)) (c j) := by
    obtain ⟨χ, hχ, htw⟩ := hFiber.of_common_weakBaseChange F E r (c j₀) (c j)
      (s j₀) (s j) a (hs j₀) (hs j) (hbc j₀) (hbc j)
    obtain ⟨k, hk, rfl⟩ := (hpow χ).mp hχ
    exact ⟨⟨k, hk⟩, htw⟩
  choose index hindex using htwist
  refine ⟨⟨index, ?_⟩⟩
  intro j j' hj
  apply hc
  have h := hindex j
  rw [hj] at h
  exact h.target_unique (hindex j')

end Langlands.Automorphic.Unramified
