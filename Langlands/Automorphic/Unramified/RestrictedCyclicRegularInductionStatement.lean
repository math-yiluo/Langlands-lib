import Langlands.Automorphic.Unramified.CyclicTransferInputsTCStatement
import Langlands.Automorphic.SupercuspidalComponent
import Langlands.Automorphic.WeakAutomorphicInduction
import Langlands.Global.Arithmetic.HarrisSetup
import Langlands.Global.Arithmetic.CyclicNormKernelCharacterProof

/-!
# Regular cyclic automorphic induction, restricted to cusps supercuspidal at a conjugate pair

Arthur–Clozel (1989), Lemma III.6.4 with Theorem III.6.2 (and Theorem III.4.2(e) in prime
degree), in the form in which the prime branch of Harris's Proposition 4.8 applies it: for a
cyclic extension `E/F` of prime degree of a CM field `F`, and a finite place `v₀ ≠ c(v₀)` of
`F` such that `v₀` and `c(v₀)` each have a single place of `E` above them, a cuspidal class
`T` over `E` with unitary central character that is supercuspidal at both places, that is
stable under no nontrivial automorphism of `E/F`, whose conjugates have components at the
place above `v₀` different from that of `T`, and that is a weak automorphic induction of a
unitary Hecke character, is weakly induced from `E` to a cuspidal class over `F`. The
conclusion is the existence clause of `CyclicRegularInductionStatement`; the rank, twist
and uniqueness clauses are dropped. The module also proves that the unrestricted statement
and its totally complex form imply the restricted one.
-/

noncomputable section

universe uF uE uV uW

set_option autoImplicit false

namespace Langlands.Automorphic.Unramified

open Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.Automorphic.CuspidalOperatorRealization

/-- Restricted regular cyclic induction (restricted B2). For `E/F` Galois of prime degree
with `F` a CM field, a finite place `v₀` of `F` different from its complex conjugate
`c(v₀)`, with unique places `w₀` and `wc` of `E` above `v₀` and `c(v₀)`, and a cuspidal
realization `T` of rank `m + 1` over `E` with unitary central character that is a weak
automorphic induction of a unitary Hecke character of some extension of `E`, is supercuspidal
at `w₀` (in the presentation `P`) and at `wc`, is stable under no `σ ≠ 1`, and has for every
`σ ≠ 1` a conjugate by `σ` whose component at `w₀` is supercuspidal and not isomorphic to
that of `P`: some cuspidal class over `F` is weakly induced from `T`. -/
def RestrictedCyclicRegularInductionStatement : Prop :=
  ∀ (F : Type uF) (E : Type uE) [Field F] [NumberField F] [NumberField.IsCMField F]
    [Field E] [NumberField E] [Algebra F E] [IsGalois F E]
    [CompactSpace (AdeleQuotient F)] [CompactSpace (AdeleQuotient E)],
    (Module.finrank F E).Prime →
    ∀ (v₀ : FinitePlace F), v₀ ≠ Harris.conjPlace F v₀ →
    ∀ (w₀ : FinitePlacesAbove E v₀) (wc : FinitePlacesAbove E (Harris.conjPlace F v₀)),
      (∀ w, w = w₀) → (∀ w, w = wc) →
    ∀ (m : ℕ) (T : CuspidalOperatorRealization E m)
      (P : CuspidalSpectralPresentation.{uE, uW} T),
      ClassFieldTheory.Global.RelativeWeilGroup.HasUnitaryCentralCharacter T →
      (P.localComponent w₀.1).IsSupercuspidal →
      T.isoClass.HasSupercuspidalComponent.{uE, uW} wc.1 →
      (∀ σ : E ≃ₐ[F] E, σ ≠ 1 → ¬ T.isoClass.IsGaloisStable σ) →
      (∀ σ : E ≃ₐ[F] E, σ ≠ 1 →
        ∃ (U : CuspidalOperatorRealization E m)
          (Q : CuspidalSpectralPresentation.{uE, uW} U),
          T.isoClass.IsGaloisConjugate σ U.isoClass ∧
          (Q.localComponent w₀.1).IsSupercuspidal ∧
          (Q.localComponent w₀.1).isoClass ≠ (P.localComponent w₀.1).isoClass) →
      ∀ (M : Type uE) [Field M] [NumberField M] [Algebra E M] (χ : HeckeCharacter M),
        χ.IsUnitary → T.isoClass.IsWeakAutomorphicInductionOf.{uE, uE, uW} χ →
        ∃ (r : ℕ) (c : IsoClass F r),
          IsoClass.IsWeakInductionOf.{uF, uE, uV, uW} c T.isoClass

/-- The totally complex form of `CyclicRegularInductionStatement` implies the restricted
form: a CM field is totally complex, `Gal(E/F)` is cyclic of prime order, a generator `σ`
and a character `η` with norm kernel exist, and a class stable under no `σ ≠ 1` is stable
under no power `σ^i` with `0 < i < [E : F]`. The other hypotheses are not used. -/
theorem restrictedCyclicRegularInduction_of_cyclicRegularInductionTC
    (h : CyclicRegularInductionTCStatement.{uF, uE, uV, uW}) :
    RestrictedCyclicRegularInductionStatement.{uF, uE, uV, uW} := by
  intro F E _ _ _ _ _ _ _ _ _ hprime v₀ _ w₀ wc _ _ m T P hT _ _ hns _ M _ _ _ χ _ _
  have : Fact (Module.finrank F E).Prime := ⟨hprime⟩
  have : IsCyclic (E ≃ₐ[F] E) :=
    isCyclic_of_prime_card (IsGalois.card_aut_eq_finrank F E)
  obtain ⟨σ, hσ⟩ := IsCyclic.exists_generator (α := E ≃ₐ[F] E)
  have horder : orderOf σ = Module.finrank F E := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hσ, IsGalois.card_aut_eq_finrank]
  obtain ⟨η, hη⟩ := (HeckeCharacter.cyclicNormKernelCharacter.{uF, uE} F E).1
  obtain ⟨r, c, -, hind, -, -⟩ := h F E σ hσ η hη m T hT fun i hi hil =>
    hns _ (pow_ne_one_of_lt_orderOf hi.ne' (horder ▸ hil))
  exact ⟨r, c, hind⟩

/-- `CyclicRegularInductionStatement` implies the restricted form, through its totally
complex form (forget the instance `[NumberField.IsTotallyComplex F]`). -/
theorem restrictedCyclicRegularInduction_of_cyclicRegularInduction
    (h : CyclicRegularInductionStatement.{uF, uE, uV, uW}) :
    RestrictedCyclicRegularInductionStatement.{uF, uE, uV, uW} :=
  restrictedCyclicRegularInduction_of_cyclicRegularInductionTC
    fun F E _ _ _ _ _ _ _ _ _ => h F E

end Langlands.Automorphic.Unramified
