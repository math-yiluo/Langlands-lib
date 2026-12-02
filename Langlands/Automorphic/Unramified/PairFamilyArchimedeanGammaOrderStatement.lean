import Langlands.Automorphic.Unramified.NormTwistedPairGammaOrder

/-!
# The archimedean gamma order of two finite families of cuspidal pairs

Statement only (no proof). Let `E/F` be an extension of number fields, `D j` (`j ∈ J`) a finite
family of automorphic pair setups over `F` of ranks depending on `j`, each twisted by a Hecke
character `η j` of `F` trivial at infinity, and `U i` (`i ∈ I`) a finite family of automorphic
pair setups over `E` of ranks depending on `i`. If at almost all finite places the products of
the local factors of the two families match, then at every complex point the sum over `j` of
the orders of the archimedean gamma functions of the pairs `D j` equals the sum over `i` of the
orders of the archimedean gamma functions of the pairs `U i`.

The archimedean gamma function of a setup is `ε_∞(s) L_∞(1 - s, π^∨ × π'^∨) / L_∞(s, π × π')`,
built from the archimedean parameters recorded in the setup. See the paired Markdown.
-/

noncomputable section

set_option autoImplicit false

universe uF uE uP uQ uJ uI

namespace Langlands.Global.CuspidalPairFunctionalEquation

open Filter Langlands.Global.FunctionalEquationComparison Langlands.Global.CompletionPadic
open Langlands.Global.AdelicFunctoriality LocalFactor RankinSelberg
open scoped NumberField Classical

variable {F : Type uF} {E : Type uE} [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] [CompactSpace (AdeleQuotient F)] [CompactSpace (AdeleQuotient E)]
variable {J : Type uJ} [Fintype J] {I : Type uI} [Fintype I]
variable {ψ : HarmonicAnalysis.UnitaryAdditiveCharacter (Adeles F)}
  {ψE : HarmonicAnalysis.UnitaryAdditiveCharacter (Adeles E)}

/-- Cofinite spherical matching of a finite family of twisted pairs over `F` with a finite
family of pairs over `E`, the ranks of the pairs depending on the index, for both the ordinary
and the contragredient factors: at almost all finite places `v` of `F`, every pair `D j` is
spherical at `v`, every pair `U i` is spherical at every place above `v`, the places above `v`
are unramified, and the product over `j` of the local L-factors of `D j` twisted by `η j` at `v`
equals the product over the places `w` above `v` and over `i` of the local L-factors of `U i` at
`w`; likewise for the dual L-factors. -/
def CofiniteSphericalPairRankFamilyMatching {r t : J → ℕ} {m n : I → ℕ}
    (D : (j : J) → AutomorphicTwistSetup.{uF,uP} ψ (r j) (t j)) (η : J → HeckeCharacter F)
    (U : (i : I) → AutomorphicTwistSetup.{uE,uQ} ψE (m i) (n i)) : Prop :=
  ∀ᶠ v : FinitePlace F in cofinite,
    (∀ j, (D j).SphericalAt v) ∧
    (∀ (i : I) (w : FinitePlacesAbove E v), (U i).SphericalAt w.1) ∧
    (∀ w : FinitePlacesAbove E v, w.1.asIdeal.ramificationIdx (𝓞 F) = 1) ∧
    ∀ z : ℂ,
      ∏ j, ((D j).localFactors (η j) (.inr v)).lFactor z =
        (numberFieldProductFactors (fun i => (U i).localFactors 1) (.inr v)).lFactor z ∧
      ∏ j, ((D j).localFactors (η j) (.inr v)).dualLFactor z =
        (numberFieldProductFactors (fun i => (U i).localFactors 1) (.inr v)).dualLFactor z

/-- **The archimedean gamma order of two families of pairs.** Let `D j` be finitely many
automorphic pair setups over `F` and `U i` finitely many over `E`, of ranks depending on the
index, all with the functional-equation inputs of their determinant twists, and let `η j` be
Hecke characters of `F` trivial at infinity. If the twisted family `(D j, η j)` and the family
`U i` match cofinitely at the spherical places, then at every `s : ℂ` the sum over `j` of the
orders at `s` of the archimedean gamma functions `ε_∞(z) L_∞^∨(1 - z) / L_∞(z)` of the pairs
`D j` equals the sum over `i` of the orders at `s` of the archimedean gamma functions of the
pairs `U i`. -/
def PairFamilyArchimedeanGammaOrderStatement : Prop :=
  ∀ (F : Type uF) (E : Type uE) [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [CompactSpace (AdeleQuotient F)] [CompactSpace (AdeleQuotient E)]
    (J : Type uJ) [Fintype J] (I : Type uI) [Fintype I]
    {ψ : HarmonicAnalysis.UnitaryAdditiveCharacter (Adeles F)}
    {ψE : HarmonicAnalysis.UnitaryAdditiveCharacter (Adeles E)}
    {r t : J → ℕ} {m n : I → ℕ}
    (D : (j : J) → AutomorphicTwistSetup.{uF,uP} ψ (r j) (t j)) (η : J → HeckeCharacter F)
    (U : (i : I) → AutomorphicTwistSetup.{uE,uQ} ψE (m i) (n i)),
    (∀ j, (D j).HasEngineInputs) → (∀ i, (U i).HasEngineInputs) →
    (∀ j, (η j).HasPrescribedInfinityComponent 1) →
    CofiniteSphericalPairRankFamilyMatching D η U → ∀ s : ℂ,
      ∑ j, meromorphicOrderAt
          (fun z => (D j).infiniteEpsilon z * (D j).dualInfiniteL (1 - z) / (D j).infiniteL z) s =
        ∑ i, meromorphicOrderAt
          (fun z => (U i).infiniteEpsilon z * (U i).dualInfiniteL (1 - z) / (U i).infiniteL z) s

end Langlands.Global.CuspidalPairFunctionalEquation
