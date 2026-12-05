import Langlands.Correspondence.HenniartCyclicBaseChange
import Langlands.Global.CompletionPadicTower
import Langlands.Global.AdelicFunctoriality.UniquePlaceCompletion
import Mathlib.Algebra.Field.Shrink
import Mathlib.Algebra.Algebra.Shrink
import Mathlib.RingTheory.Finiteness.Small

/-! # The local cyclic step at a place with a single place above it -/

noncomputable section

universe uF uE

set_option autoImplicit false

open scoped NumberField Langlands.Global.AdelicFunctoriality.FiniteExtension

namespace Langlands.Automorphic.Unramified

open IsDedekindDomain
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.Global.CompletionPadic
open Langlands.Henniart.Numerical

section Completions

variable {F : Type uF} {E : Type uE} [Field F] [Field E] [NumberField F] [NumberField E]
  [Algebra F E] (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 E))
  [w.asIdeal.LiesOver v.asIdeal]

/-- A finite place above `v` has the same rational place below it as `v`. -/
theorem rationalPlace_eq_of_liesOver : rationalPlace w = rationalPlace v := by
  have := Ideal.LiesOver.trans w.asIdeal v.asIdeal (rationalPlace v).asIdeal
  exact HeightOneSpectrum.ext (Ideal.over_def w.asIdeal (rationalPlace v).asIdeal).symm

/-- A finite place above `v` has the residue prime of `v`. -/
theorem residuePrime_eq_of_liesOver : residuePrime w = residuePrime v :=
  congrArg (fun q => (Rat.HeightOneSpectrum.primesEquiv q : ℕ)) (rationalPlace_eq_of_liesOver v w)

/-- The completion embedding at `w` over `v` commutes with the canonical maps from `ℚ_p`. -/
theorem completionMap_comp_padicMap_of_liesOver :
    (FiniteExtension.completionMap v w).comp (padicMap v) =
      padicMapAt w (residuePrime_eq_of_liesOver v w) := by
  have := Ideal.LiesOver.trans w.asIdeal v.asIdeal (rationalPlace v).asIdeal
  rw [padicMapAt_eq_of_rationalPlace_eq w (rationalPlace v) (rationalPlace_eq_of_liesOver v w)]
  unfold padicMap
  rw [← RingHom.comp_assoc, ClassFieldTheory.Global.CompletionTower.completionMap_comp]

/-- The completion `E_w`, with its canonical `ℚ_p`-algebra structure over the residue prime
of `v`. -/
abbrev upperPadicField : PadicField.{uE} (residuePrime v) :=
  padicFieldAt w (residuePrime_eq_of_liesOver v w)

/-- The completion embedding `F_v → E_w` as a map of `ℚ_p`-algebras. -/
def completionPadicAlgHom :
    letI := (padicField v).algebra
    letI := (upperPadicField v w).algebra
    (padicField v).Carrier →ₐ[Padic (residuePrime v)] (upperPadicField v w).Carrier :=
  letI := (padicField v).algebra
  letI := (upperPadicField v w).algebra
  { FiniteExtension.completionMap v w with
    commutes' := fun x => DFunLike.congr_fun (completionMap_comp_padicMap_of_liesOver v w) x }

@[simp] theorem completionPadicAlgHom_apply (x : (padicField v).Carrier) :
    completionPadicAlgHom v w x = FiniteExtension.completionMap v w x := rfl

include v in
theorem small_adicCompletion_liesOver : Small.{uF} (w.adicCompletion E) :=
  Module.Finite.small (v.adicCompletion F) (w.adicCompletion E)

/-- A copy of `E_w` in the universe of `F`: the field `Shrink.{uF} E_w` with the transported
`ℚ_p`-algebra structure. -/
def upperPadicFieldSmall : PadicField.{uF} (residuePrime v) :=
  letI := (upperPadicField v w).algebra
  haveI := (upperPadicField v w).finiteDimensional
  letI : Small.{uF} (w.adicCompletion E) := small_adicCompletion_liesOver v w
  { Carrier := Shrink.{uF} (w.adicCompletion E)
    field := inferInstance
    algebra := inferInstance
    finiteDimensional := LinearEquiv.finiteDimensional
      (Shrink.algEquiv (Padic (residuePrime v)) (w.adicCompletion E)).symm.toLinearEquiv }

/-- The identification of the copy with the actual completion `E_w`. -/
def upperPadicFieldSmallEquiv :
    letI := (upperPadicField v w).algebra
    (upperPadicFieldSmall v w).Carrier ≃ₐ[Padic (residuePrime v)]
      (upperPadicField v w).Carrier :=
  letI := (upperPadicField v w).algebra
  letI : Small.{uF} (w.adicCompletion E) := small_adicCompletion_liesOver v w
  Shrink.algEquiv (Padic (residuePrime v)) (w.adicCompletion E)

/-- The completion embedding `F_v → E_w`, followed by the identification of `E_w` with its
copy in the universe of `F`. -/
def upperPadicFieldSmallEmbedding :
    letI := (padicField v).algebra
    (padicField v).Carrier →ₐ[Padic (residuePrime v)] (upperPadicFieldSmall v w).Carrier :=
  letI := (padicField v).algebra
  letI := (upperPadicField v w).algebra
  (upperPadicFieldSmallEquiv v w).symm.toAlgHom.comp (completionPadicAlgHom v w)

theorem upperPadicFieldSmallEquiv_embedding (x : (padicField v).Carrier) :
    upperPadicFieldSmallEquiv v w (upperPadicFieldSmallEmbedding v w x) =
      FiniteExtension.completionMap v w x := by
  let := (padicField v).algebra
  let := (upperPadicField v w).algebra
  exact (upperPadicFieldSmallEquiv v w).apply_symm_apply _

/-- The identification of the copy with `E_w`, as an isomorphism of `F_v`-algebras for the
completion algebra on `E_w` and the algebra of the embedding on the copy. -/
def upperPadicFieldSmallBaseEquiv :
    letI := Weil.Local.extensionAlgebra (padicField v) (upperPadicFieldSmall v w)
      (upperPadicFieldSmallEmbedding v w)
    w.adicCompletion E ≃ₐ[v.adicCompletion F] (upperPadicFieldSmall v w).Carrier :=
  letI := (upperPadicField v w).algebra
  letI := Weil.Local.extensionAlgebra (padicField v) (upperPadicFieldSmall v w)
    (upperPadicFieldSmallEmbedding v w)
  { (upperPadicFieldSmallEquiv v w).symm.toRingEquiv with
    commutes' := fun _ => rfl }

end Completions

section Step

variable {F : Type uF} {E : Type uE} [Field F] [Field E] [NumberField F] [NumberField E]
  [Algebra F E] [IsGalois F E] {v : HeightOneSpectrum (𝓞 F)} (w : FinitePlacesAbove E v)

/-- The extension of completions at a place `v` with a single place `w` above it, as a cyclic
step of prime degree in the universe of `F`: base `F_v`, top the copy of `E_w` in the universe
of `F`, embedding induced by the completion map. -/
def uniquePlaceCyclicPrimeStep (hw : ∀ w' : FinitePlacesAbove E v, w' = w)
    (hprime : (Module.finrank F E).Prime) : CyclicPrimeStep.{uF} (residuePrime v) :=
  letI : w.1.asIdeal.LiesOver v.asIdeal := w.2
  { base := padicField v
    top := upperPadicFieldSmall v w.1
    embedding := upperPadicFieldSmallEmbedding v w.1
    isGalois := by
      let := Weil.Local.extensionAlgebra (padicField v) (upperPadicFieldSmall v w.1)
        (upperPadicFieldSmallEmbedding v w.1)
      have := isGalois_adicCompletion v w.1
      exact IsGalois.of_algEquiv (upperPadicFieldSmallBaseEquiv v w.1)
    card_prime := by
      let := Weil.Local.extensionAlgebra (padicField v) (upperPadicFieldSmall v w.1)
        (upperPadicFieldSmallEmbedding v w.1)
      have := isGalois_adicCompletion v w.1
      have : IsGalois (v.adicCompletion F) (upperPadicFieldSmall v w.1).Carrier :=
        IsGalois.of_algEquiv (upperPadicFieldSmallBaseEquiv v w.1)
      have := Weil.Local.extensionAlgebra_finiteDimensional (padicField v)
        (upperPadicFieldSmall v w.1) (upperPadicFieldSmallEmbedding v w.1)
      rw [IsGalois.card_aut_eq_finrank,
        ← (upperPadicFieldSmallBaseEquiv v w.1).toLinearEquiv.finrank_eq,
        localDegree_eq_global_of_unique w hw]
      exact hprime }

theorem uniquePlaceCyclicPrimeStep_base (hw : ∀ w' : FinitePlacesAbove E v, w' = w)
    (hprime : (Module.finrank F E).Prime) :
    (uniquePlaceCyclicPrimeStep w hw hprime).base = padicField v := rfl

/-- The degree of the step is the global degree. -/
theorem uniquePlaceCyclicPrimeStep_degree (hw : ∀ w' : FinitePlacesAbove E v, w' = w)
    (hprime : (Module.finrank F E).Prime) :
    Module.finrank F E = (uniquePlaceCyclicPrimeStep w hw hprime).degree := by
  let : w.1.asIdeal.LiesOver v.asIdeal := w.2
  let := Weil.Local.extensionAlgebra (padicField v) (upperPadicFieldSmall v w.1)
    (upperPadicFieldSmallEmbedding v w.1)
  change Module.finrank F E =
    Module.finrank (v.adicCompletion F) (upperPadicFieldSmall v w.1).Carrier
  rw [← (upperPadicFieldSmallBaseEquiv v w.1).toLinearEquiv.finrank_eq,
    localDegree_eq_global_of_unique w hw]

/-- The identification of the top of the step with the completion `E_w`. -/
def uniquePlaceCyclicPrimeStepTopEquiv (hw : ∀ w' : FinitePlacesAbove E v, w' = w)
    (hprime : (Module.finrank F E).Prime) :
    letI : w.1.asIdeal.LiesOver v.asIdeal := w.2
    letI := (padicFieldAt w.1 (residuePrime_eq_of_liesOver v w.1)).algebra
    (uniquePlaceCyclicPrimeStep w hw hprime).top.Carrier ≃ₐ[Padic (residuePrime v)]
      (padicFieldAt w.1 (residuePrime_eq_of_liesOver v w.1)).Carrier :=
  letI : w.1.asIdeal.LiesOver v.asIdeal := w.2
  upperPadicFieldSmallEquiv v w.1

/-- The identifications of the base and the top of the step with `F_v` and `E_w` are
compatible with the embedding of the step and the completion map. -/
theorem uniquePlaceCyclicPrimeStepTopEquiv_embedding
    (hw : ∀ w' : FinitePlacesAbove E v, w' = w) (hprime : (Module.finrank F E).Prime)
    (x : (uniquePlaceCyclicPrimeStep w hw hprime).base.Carrier) :
    letI : w.1.asIdeal.LiesOver v.asIdeal := w.2
    uniquePlaceCyclicPrimeStepTopEquiv w hw hprime
        ((uniquePlaceCyclicPrimeStep w hw hprime).embedding x) =
      FiniteExtension.completionMap v w.1 x := by
  let : w.1.asIdeal.LiesOver v.asIdeal := w.2
  exact upperPadicFieldSmallEquiv_embedding v w.1 x

end Step

end Langlands.Automorphic.Unramified
