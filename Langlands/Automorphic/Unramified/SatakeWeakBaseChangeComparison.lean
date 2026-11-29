import Langlands.BaseChange.UnramifiedBaseChangeHom
import Langlands.Global.CompletionPadicTower
import Langlands.Representation.Unramified.TwistedHeckeScalars
import Langlands.Representation.Unramified.WeakTransfer

/-! # Arithmetic weak base change from Satake characters -/

namespace Langlands.BaseChange

open Langlands.Correspondence Langlands.Unramified

universe u v

/-- Equality of the Satake characters under the base change homomorphism is
equivalent to the residue-degree power identity of their parameters. -/
theorem IsUnramifiedBaseChangeHom.comp_satake_eq_iff {p : ℕ} [Fact p.Prime]
    {K : PadicField.{u} p} {L : PadicField.{v} p} {d r : ℕ}
    {b : SphericalHeckeAlgebra L r →ₐ[ℂ] SphericalHeckeAlgebra K r}
    (hb : IsUnramifiedBaseChangeHom K L d r b)
    {s t : Eigenvalues (r + 1)}
    {χK : SphericalHeckeAlgebra K r →ₐ[ℂ] ℂ} {χL : SphericalHeckeAlgebra L r →ₐ[ℂ] ℂ}
    (hK : IsSatakeCharacter K r s χK) (hL : IsSatakeCharacter L r t χL) :
    χK.comp b = χL ↔ t = s.power d := by
  constructor
  · intro heq
    obtain ⟨χ, hχ⟩ := (satakeCharacter p L r).1 (s.power d)
    have h : χL = χ := heq.symm.trans (hb s χK χ hK hχ)
    apply eq_of_standardHeckeScalar_eq L
    intro i
    rw [← hL i, h, hχ i]
  · rintro rfl
    exact hb s χK χL hK hL

end Langlands.BaseChange

namespace Langlands.Automorphic.Unramified

open IsDedekindDomain
open Langlands.BaseChange Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.Global.CompletionPadic Langlands.Unramified
open scoped NumberField Langlands.Global.AdelicFunctoriality.FiniteExtension

universe uF uE

private theorem residuePrime_above_eq {F : Type uF} {E : Type uE}
    [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (v : FinitePlace F) (w : FinitePlacesAbove E v) :
    residuePrime w.1 = residuePrime v := by
  have := Ideal.LiesOver.trans w.1.asIdeal v.asIdeal (rationalPlace v).asIdeal
  have h : rationalPlace w.1 = rationalPlace v :=
    HeightOneSpectrum.ext (Ideal.over_def w.1.asIdeal (rationalPlace v).asIdeal).symm
  exact congrArg (fun q => (Rat.HeightOneSpectrum.primesEquiv q : ℕ)) h

/-- Comparison by the Satake homomorphisms of the actual completions at almost
all finite places. At a base place it retains every place of the upper field. -/
def HasMatchingBaseChangeSatakeCharacters
    (F : Type uF) (E : Type uE) [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] (r : ℕ) (s : SpectralSystem (FinitePlace F) (r + 1))
    (t : SpectralSystem (FinitePlace E) (r + 1)) : Prop :=
  ∀ᶠ v in Filter.cofinite,
    ∃ (hs : v ∉ s.exceptional)
      (ht : ∀ w : FinitePlacesAbove E v, w.1 ∉ t.exceptional),
      (∀ w : FinitePlacesAbove E v, w.1.asIdeal.ramificationIdx (𝓞 F) = 1) ∧
      ∀ w : FinitePlacesAbove E v,
        let K := padicField v
        let L := padicFieldAt w.1 (residuePrime_above_eq v w)
        ∃ (b : SphericalHeckeAlgebra L r →ₐ[ℂ] SphericalHeckeAlgebra K r)
          (χK : SphericalHeckeAlgebra K r →ₐ[ℂ] ℂ)
          (χL : SphericalHeckeAlgebra L r →ₐ[ℂ] ℂ),
          IsUnramifiedBaseChangeHom K L (w.1.asIdeal.inertiaDeg (𝓞 F)) r b ∧
          IsSatakeCharacter K r (s.eigenvalues v hs) χK ∧
          IsSatakeCharacter L r (t.eigenvalues w.1 (ht w)) χL ∧ χK.comp b = χL

/-- The comparison of Satake characters is exactly arithmetic weak base change
for the supplied spectra of a fixed positive rank. -/
def SatakeWeakBaseChangeComparisonStatement : Prop :=
  ∀ (F : Type uF) (E : Type uE) [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] (r : ℕ) (s : SpectralSystem (FinitePlace F) (r + 1))
    (t : SpectralSystem (FinitePlace E) (r + 1)),
    HasMatchingBaseChangeSatakeCharacters F E r s t ↔ t.IsArithmeticWeakBaseChangeOf s

/-- Apply the local comparison at each upper place and preserve the same
cofinite set of base places in both directions. -/
theorem satakeWeakBaseChangeComparison : SatakeWeakBaseChangeComparisonStatement.{uF, uE} := by
  intro F E _ _ _ _ _ r s t
  constructor
  · intro h
    filter_upwards [h] with v hv
    obtain ⟨hs, ht, he, hχ⟩ := hv
    refine ⟨hs, ht, he, fun w => ?_⟩
    obtain ⟨b, χK, χL, hb, hK, hL, heq⟩ := hχ w
    exact (hb.comp_satake_eq_iff hK hL).mp heq
  · intro h
    filter_upwards [h] with v hv
    obtain ⟨hs, ht, he, hpowers⟩ := hv
    refine ⟨hs, ht, he, fun w => ?_⟩
    let K := padicField v
    let L := padicFieldAt w.1 (residuePrime_above_eq v w)
    obtain ⟨b, hb⟩ := (unramifiedBaseChangeHom (residuePrime v) K L
      (w.1.asIdeal.inertiaDeg (𝓞 F)) r).exists
    obtain ⟨χK, hK⟩ := (satakeCharacter (residuePrime v) K r).1 (s.eigenvalues v hs)
    obtain ⟨χL, hL⟩ := (satakeCharacter (residuePrime v) L r).1 (t.eigenvalues w.1 (ht w))
    exact ⟨b, χK, χL, hb, hK, hL, (hb.comp_satake_eq_iff hK hL).mpr (hpowers w)⟩

end Langlands.Automorphic.Unramified
