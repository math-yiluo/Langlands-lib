import Langlands.Automorphic.Unramified.CyclicTransferInputsTCStatement
import Langlands.Automorphic.SupercuspidalComponent
import Langlands.Global.Arithmetic.HarrisSetup
import Langlands.Global.Arithmetic.CyclicNormKernelCharacterProof

/-!
# Cyclic stable descent, restricted to cusps supercuspidal at a conjugate pair

Arthur–Clozel (1989), Chapter III, Theorem 4.2(d) (prime degree; Lemma 6.3 for every cyclic
degree), in the form in which the singleton branch of Harris's Proposition 4.8 applies it:
for a cyclic extension `E/F` of prime degree of CM fields, and a finite place `v₀ ≠ c(v₀)`
of `F` such that `v₀` and `c(v₀)` each have a single place of `E` above them, a cuspidal
class `T` over `E` with unitary central character that is supercuspidal at both places and
stable under every automorphism of `E/F` is a weak base change of a cuspidal class over
`F`. The conclusion is the existence clause of `CyclicStableDescentStatement`; the three
clauses on the twists of the descent by the powers of a character with norm kernel are
dropped. The module also proves that the unrestricted statement and its totally complex
form imply the restricted one.
-/

noncomputable section

universe uF uE uV uW

set_option autoImplicit false

namespace Langlands.Automorphic.Unramified

open Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.Automorphic.CuspidalOperatorRealization

/-- Restricted cyclic stable descent (restricted B1). For CM fields `F ⊆ E` with `E/F` Galois
of prime degree, a finite place `v₀` of `F` different from its complex conjugate `c(v₀)`, with
unique places `w₀` and `wc` of `E` above `v₀` and `c(v₀)`, and a cuspidal realization `T`
over `E` with unitary central character that has a supercuspidal component at `w₀` and at
`wc` and is stable under every automorphism of `E/F`: some cuspidal class over `F` has `T`
as a weak base change. -/
def RestrictedCyclicStableDescentStatement : Prop :=
  ∀ (F : Type uF) (E : Type uE) [Field F] [NumberField F] [NumberField.IsCMField F]
    [Field E] [NumberField E] [NumberField.IsCMField E] [Algebra F E] [IsGalois F E]
    [CompactSpace (AdeleQuotient F)] [CompactSpace (AdeleQuotient E)],
    (Module.finrank F E).Prime →
    ∀ (v₀ : FinitePlace F), v₀ ≠ Harris.conjPlace F v₀ →
    ∀ (w₀ : FinitePlacesAbove E v₀) (wc : FinitePlacesAbove E (Harris.conjPlace F v₀)),
      (∀ w, w = w₀) → (∀ w, w = wc) →
    ∀ (r : ℕ) (T : CuspidalOperatorRealization E r),
      ClassFieldTheory.Global.RelativeWeilGroup.HasUnitaryCentralCharacter T →
      T.isoClass.HasSupercuspidalComponent.{uE, uW} w₀.1 →
      T.isoClass.HasSupercuspidalComponent.{uE, uW} wc.1 →
      (∀ σ : E ≃ₐ[F] E, T.isoClass.IsGaloisStable σ) →
      ∃ c : IsoClass F r, IsoClass.IsWeakBaseChangeOf.{uF, uE, uV, uW} T.isoClass c

/-- The totally complex form of `CyclicStableDescentStatement` implies the restricted form: a
CM field is totally complex, `Gal(E/F)` is cyclic of prime order, so it has a generator, `T`
is stable under it, and a character `η` with norm kernel exists. The CM structure of `E` and
the hypotheses at the two places are not used. -/
theorem restrictedCyclicStableDescent_of_cyclicStableDescentTC
    (h : CyclicStableDescentTCStatement.{uF, uE, uV, uW}) :
    RestrictedCyclicStableDescentStatement.{uF, uE, uV, uW} := by
  intro F E _ _ _ _ _ _ _ _ _ _ hprime v₀ _ w₀ wc _ _ r T hT _ _ hst
  have : Fact (Module.finrank F E).Prime := ⟨hprime⟩
  have : IsCyclic (E ≃ₐ[F] E) :=
    isCyclic_of_prime_card (IsGalois.card_aut_eq_finrank F E)
  obtain ⟨σ, hσ⟩ := IsCyclic.exists_generator (α := E ≃ₐ[F] E)
  obtain ⟨η, hη⟩ := (HeckeCharacter.cyclicNormKernelCharacter.{uF, uE} F E).1
  obtain ⟨c, hbc, -⟩ := h F E σ hσ η hη r T hT (hst σ)
  exact ⟨c, hbc⟩

/-- `CyclicStableDescentStatement` implies the restricted form, through its totally complex
form (forget the instance `[NumberField.IsTotallyComplex F]`). -/
theorem restrictedCyclicStableDescent_of_cyclicStableDescent
    (h : CyclicStableDescentStatement.{uF, uE, uV, uW}) :
    RestrictedCyclicStableDescentStatement.{uF, uE, uV, uW} :=
  restrictedCyclicStableDescent_of_cyclicStableDescentTC
    fun F E _ _ _ _ _ _ _ _ _ => h F E

end Langlands.Automorphic.Unramified
