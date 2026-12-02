import Langlands.Automorphic.Unramified.NormTwistedPairGammaOrder

/-!
# Localization of the gamma order for two finite families of cuspidal pairs

Statement only (no proof). Let `E/F` be an extension of number fields. Let `D j` (`j ∈ J`) be a
finite family of automorphic pair setups over `F`, each twisted by a Hecke character `η j` of
`F` that is trivial at infinity, and `U i` (`i ∈ I`) a finite family of automorphic pair setups
over `E`. If at almost all finite places `v` of `F` the product over `j` of the local factors
of the twisted pairs at `v` equals the product over `i` and over the places `w` of `E` above `v`
of the local factors of the pairs `U i` at `w`, then at every finite place `v` of `F` and every
complex point the orders of the local gamma factors satisfy the same additive relation.

`Langlands.Global.CuspidalPairFunctionalEquation.normTwistedPairGammaOrder` is the case of one
pair over `F` with the trivial twist. See the paired Markdown.
-/

noncomputable section

set_option autoImplicit false

universe uF uE uV uW uJ uI

namespace Langlands.Global.CuspidalPairFunctionalEquation

open Filter Langlands.Global.FunctionalEquationComparison Langlands.Global.CompletionPadic
open Langlands.Global.AdelicFunctoriality LocalFactor RankinSelberg
open scoped NumberField Classical

variable {F : Type uF} {E : Type uE} [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] [CompactSpace (AdeleQuotient F)] [CompactSpace (AdeleQuotient E)]
variable {J : Type uJ} [Fintype J] {I : Type uI} [Fintype I]
variable {ψ : HarmonicAnalysis.UnitaryAdditiveCharacter (Adeles F)}
  {ψE : HarmonicAnalysis.UnitaryAdditiveCharacter (Adeles E)} {r t m n : ℕ}

/-- Cofinite spherical matching of a finite family of twisted pairs over `F` with a finite
family of pairs over `E`, for both the ordinary and the contragredient factors: at almost all
finite places `v` of `F`, every pair `D j` is spherical at `v`, every pair `U i` is spherical at
every place above `v`, the places above `v` are unramified, and the product over `j` of the
local L-factors of `D j` twisted by `η j` at `v` equals the product over the places `w` above
`v` and over `i` of the local L-factors of `U i` at `w`; likewise for the dual L-factors. -/
def CofiniteSphericalPairFamilyMatching (D : J → AutomorphicTwistSetup.{uF,uV} ψ r t)
    (η : J → HeckeCharacter F) (U : I → AutomorphicTwistSetup.{uE,uW} ψE m n) : Prop :=
  ∀ᶠ v : FinitePlace F in cofinite,
    (∀ j, (D j).SphericalAt v) ∧
    (∀ (i : I) (w : FinitePlacesAbove E v), (U i).SphericalAt w.1) ∧
    (∀ w : FinitePlacesAbove E v, w.1.asIdeal.ramificationIdx (𝓞 F) = 1) ∧
    ∀ z : ℂ,
      ∏ j, ((D j).localFactors (η j) (.inr v)).lFactor z =
        (numberFieldProductFactors (fun i => (U i).localFactors 1) (.inr v)).lFactor z ∧
      ∏ j, ((D j).localFactors (η j) (.inr v)).dualLFactor z =
        (numberFieldProductFactors (fun i => (U i).localFactors 1) (.inr v)).dualLFactor z

/-- **Localization of the gamma order for two families of pairs.** Let `D j` be finitely many
automorphic pair setups over `F` of ranks `(r + 1, t + 1)` and `U i` finitely many over `E` of
ranks `(m + 1, n + 1)`, all with the functional-equation inputs of their determinant twists, and
let `η j` be Hecke characters of `F` trivial at infinity. If the twisted family `(D j, η j)` and
the family `U i` match cofinitely at the spherical places, then at every finite place `v` of `F`
and every `s : ℂ` the sum over `j` of the orders at `s` of the local gamma factors of `D j`
twisted by `η j` at `v` equals the sum, over the places `w` of `E` above `v` and over `i`, of
the orders at `s` of the local gamma factors of `U i` at `w`. -/
def PairFamilyGammaOrderStatement : Prop :=
  ∀ (F : Type uF) (E : Type uE) [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [CompactSpace (AdeleQuotient F)] [CompactSpace (AdeleQuotient E)]
    (J : Type uJ) [Fintype J] (I : Type uI) [Fintype I]
    {ψ : HarmonicAnalysis.UnitaryAdditiveCharacter (Adeles F)}
    {ψE : HarmonicAnalysis.UnitaryAdditiveCharacter (Adeles E)} {r t m n : ℕ},
    ∀ (D : J → AutomorphicTwistSetup.{uF,uV} ψ r t) (η : J → HeckeCharacter F)
      (U : I → AutomorphicTwistSetup.{uE,uW} ψE m n),
      (∀ j, (D j).HasEngineInputs) → (∀ i, (U i).HasEngineInputs) →
      (∀ j, (η j).HasPrescribedInfinityComponent 1) →
      CofiniteSphericalPairFamilyMatching D η U → ∀ (v : FinitePlace F) (s : ℂ),
        ∑ j, meromorphicOrderAt ((D j).localFactors (η j) (.inr v)).gamma s =
          ∑ w : FinitePlacesAbove E v, ∑ i,
            meromorphicOrderAt ((U i).localFactors 1 (.inr w.1)).gamma s

end Langlands.Global.CuspidalPairFunctionalEquation
