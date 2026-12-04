import Langlands.Automorphic.Unramified.RestrictedCyclicStableDescentStatement

/-!
# Restricted cyclic stable descent with its fibre

Arthur–Clozel (1989), Chapter III, Theorem 4.2(d), printed p. 202, for a cyclic extension
`E/F` of prime degree of CM fields and a finite place `v₀ ≠ c(v₀)` of `F` such that `v₀` and
`c(v₀)` each have a single place of `E` above them. A cuspidal class `T` over `E` with unitary
central character that is supercuspidal at both places and stable under every automorphism
of `E/F` is a weak base change of a cuspidal class `c` over `F`. For a Hecke character `η` of
`F` with norm kernel, the twists of `c` by `η ^ i`, `i < [E : F]`, exist, they are exactly the
cuspidal classes of which `T` is a weak base change, and their exponents are unique.

The hypotheses are those of `RestrictedCyclicStableDescentStatement`, and the four clauses of
the conclusion are those of `CyclicStableDescentTCStatement`. The module proves that the
statement implies `RestrictedCyclicStableDescentStatement` and follows from
`CyclicStableDescentTCStatement`.
-/

noncomputable section

universe uF uE uV uW

set_option autoImplicit false

namespace Langlands.Automorphic.Unramified

open Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.Automorphic.CuspidalOperatorRealization

/-- Restricted cyclic stable descent together with the description of its fibre by the
twists by the powers of a character with norm kernel, and the uniqueness of their
exponents. -/
def RestrictedCyclicStableDescentFibreStatement : Prop :=
  ∀ (F : Type uF) (E : Type uE) [Field F] [NumberField F] [NumberField.IsCMField F]
    [Field E] [NumberField E] [NumberField.IsCMField E] [Algebra F E] [IsGalois F E]
    [CompactSpace (AdeleQuotient F)] [CompactSpace (AdeleQuotient E)],
    (Module.finrank F E).Prime →
    ∀ (v₀ : FinitePlace F), v₀ ≠ Harris.conjPlace F v₀ →
    ∀ (w₀ : FinitePlacesAbove E v₀) (wc : FinitePlacesAbove E (Harris.conjPlace F v₀)),
      (∀ w, w = w₀) → (∀ w, w = wc) →
    ∀ η : HeckeCharacter F, η.HasNormKernel E →
    ∀ (r : ℕ) (T : CuspidalOperatorRealization E r),
      ClassFieldTheory.Global.RelativeWeilGroup.HasUnitaryCentralCharacter T →
      T.isoClass.HasSupercuspidalComponent.{uE, uW} w₀.1 →
      T.isoClass.HasSupercuspidalComponent.{uE, uW} wc.1 →
      (∀ σ : E ≃ₐ[F] E, T.isoClass.IsGaloisStable σ) →
      ∃ c : IsoClass F r,
        IsoClass.IsWeakBaseChangeOf.{uF, uE, uV, uW} T.isoClass c ∧
        (∀ i < Module.finrank F E, ∃ c' : IsoClass F r,
          IsoClass.IsFiniteOrderDeterminantTwist (η ^ i) c c') ∧
        (∀ c' : IsoClass F r, IsoClass.IsWeakBaseChangeOf.{uF, uE, uV, uW} T.isoClass c' ↔
          ∃ i < Module.finrank F E, IsoClass.IsFiniteOrderDeterminantTwist (η ^ i) c c') ∧
        ∀ (i j : ℕ) (c' : IsoClass F r), i < Module.finrank F E → j < Module.finrank F E →
          IsoClass.IsFiniteOrderDeterminantTwist (η ^ i) c c' →
          IsoClass.IsFiniteOrderDeterminantTwist (η ^ j) c c' → i = j

/-- The fibre statement contains the existence statement: a character with norm kernel
exists for a cyclic extension, and the first clause is the existence. -/
theorem restrictedCyclicStableDescent_of_fibre
    (h : RestrictedCyclicStableDescentFibreStatement.{uF, uE, uV, uW}) :
    RestrictedCyclicStableDescentStatement.{uF, uE, uV, uW} := by
  intro F E _ _ _ _ _ _ _ _ _ _ hprime v₀ hv w₀ wc hw hwc r T hT hs hsc hst
  have : Fact (Module.finrank F E).Prime := ⟨hprime⟩
  have : IsCyclic (E ≃ₐ[F] E) :=
    isCyclic_of_prime_card (IsGalois.card_aut_eq_finrank F E)
  obtain ⟨η, hη⟩ := (HeckeCharacter.cyclicNormKernelCharacter.{uF, uE} F E).1
  obtain ⟨c, hbc, -⟩ := h F E hprime v₀ hv w₀ wc hw hwc η hη r T hT hs hsc hst
  exact ⟨c, hbc⟩

/-- The totally complex form of `CyclicStableDescentStatement` implies the restricted fibre
statement: a CM field is totally complex, and `Gal(E/F)` is cyclic of prime order, so it
has a generator under which `T` is stable. -/
theorem restrictedCyclicStableDescentFibre_of_cyclicStableDescentTC
    (h : CyclicStableDescentTCStatement.{uF, uE, uV, uW}) :
    RestrictedCyclicStableDescentFibreStatement.{uF, uE, uV, uW} := by
  intro F E _ _ _ _ _ _ _ _ _ _ hprime v₀ _ w₀ wc _ _ η hη r T hT _ _ hst
  have : Fact (Module.finrank F E).Prime := ⟨hprime⟩
  have : IsCyclic (E ≃ₐ[F] E) :=
    isCyclic_of_prime_card (IsGalois.card_aut_eq_finrank F E)
  obtain ⟨σ, hσ⟩ := IsCyclic.exists_generator (α := E ≃ₐ[F] E)
  exact h F E σ hσ η hη r T hT (hst σ)

end Langlands.Automorphic.Unramified
