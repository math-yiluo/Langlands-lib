import Langlands.Representation.RealReductive.InducedCartanCharacterStatement

/-!
# The parts of the characters of induced representations on Cartan subgroups

`InducedCartanCharacterStatement R` (Knapp 1986, §X.3, (10.20)–(10.27), printed pp. 347–353)
gives the values of a regular character `Θ` of the normalized induced representation
`π_{δ,ν} = P.normalizedInduction δ ν` of basic data on the Cartan subgroups of `⁰G`. This module
defines the induced class function `Θ_ind = P.inducedCharacter Θ_δ ν` and states four
propositions about `R` which together imply the statement:

* `NormalizedInductionNontrivialStatement R`: the normalized induced representation of a
  nonzero representation of `M` is nonzero;
* `InducedCharacterDistributionStatement R`: for basic data `(δ, ν)`, a regular character
  `Θ_δ` of `δ` and every test function `f`, `f Θ_ind` is integrable on `⁰G` and the trace of
  `π_{δ,ν}(f)` is `∫ f Θ_ind` (the induced character formula in distribution form);
* `LeviClassRepresentativesStatement R`: for a regular `g ∈ ⁰G`, the `MA`-conjugacy classes
  of the elements of `MA` that are `⁰G`-conjugate to `g` have a finite set of representatives;
* `InducingCharacterTermInvarianceStatement R`: the term `|D_{MA}(z)|^{1/2} Θ_δ(m) e^{ν(H)}`
  of `inducingCharacterTerm` is invariant under conjugation by `MA`.

`InducedCartanCharacterReductionStatement R` is the implication from the four propositions to
`InducedCartanCharacterStatement R`, at the same universes.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

open MeasureTheory
open scoped Langlands.RealReductive

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

namespace ParabolicPair

variable {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)

/-- **The induced class function** `Θ_ind` on `⁰G`, derived from Knapp 1986, §X.3, (10.26),
printed p. 350, and Lemma 10.17, printed p. 351, by a termwise Weyl average and the grouping of
the Cartan subgroups of `MA` of printed p. 353 (see the paired Markdown; it is not the printed
(10.27)). At a regular `g ∈ ⁰G` for which the `MA`-conjugacy classes of the elements of
`MA = P.leviSubgroup` that are `⁰G`-conjugate to `g` have a finite set of representatives
(`IsLeviClassRepresentatives`), its value is
`|D_G(g)|^{-1/2} Σ_{x ∈ s} |D_{MA}(x)|^{1/2} (Θ_δ ⊗ e^ν)(x)` (the terms being
`inducingCharacterTerm`) for one such set `s`, chosen by `Classical.choose`; elsewhere it is `0`.
When the terms are invariant under conjugation by `MA` the value does not depend on the chosen
set. At a regular `g` no `⁰G`-conjugate of which lies in `MA` the only such set is empty and the
value is `0`. The sum runs over distinct `MA`-classes; it agrees with the sum over Weyl cosets
off a null set, and the function serves as an almost-everywhere density. -/
def inducedCharacter (Θδ : P.zeroLevi.zeroGroup → ℂ) (ν : P.ComplexDual) (g : R.zeroGroup) :
    ℂ := by
  classical
  exact
    if h : R.IsRegular (g : G) ∧ ∃ s : Finset P.leviSubgroup, P.IsLeviClassRepresentatives g s
    then
      ((Real.sqrt |R.weylDiscriminant (g : G)| : ℂ))⁻¹ *
        ∑ x ∈ h.2.choose, P.inducingCharacterTerm Θδ ν x
    else 0

end ParabolicPair

/-- **Induced representations of nonzero representations are nonzero.** For a parabolic pair
`P` of `R`, a Hilbert representation `σ` of `M` on a nonzero space and every `ν ∈ 𝔞_ℂ^*`, the
space of the normalized induced representation `P.normalizedInduction σ ν` is nonzero. -/
def NormalizedInductionNontrivialStatement (R : RealReductiveGroup 𝔸 G) : Prop :=
  R.IsConnectedRealPoints →
  ∀ (P : ParabolicPair R) (σ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup)
    (ν : P.ComplexDual), Nontrivial σ.Space → Nontrivial (P.normalizedInduction σ ν).Space

/-- **The induced character formula in distribution form**, derived from Knapp 1986, §X.3: the
trace computation (10.20)–(10.26) and Lemma 10.17, printed pp. 347–351, the grouping of printed
p. 353, and the local integrability argument of Lemma 10.20 and Proposition 10.21, printed
pp. 353–354, extended to the slice `⁰G` of real points of a connected reductive group (see the
paired Markdown). Let `R` have connected real points, `P = MAN` a parabolic pair, `(δ, ν)`
basic data, `Θ_δ` a regular character function of `δ` on `⁰M` for a Haar measure of `⁰M`, `χ` a
character of `A_G` by whose inverse `A_G` acts on `π_{δ,ν} = P.normalizedInduction δ ν`, and `μ`
a Haar measure of `⁰G`. Then for every test function `f ∈ C_c^∞(G, χ)` the function
`f Θ_ind` on `⁰G` is `μ`-integrable, with `Θ_ind = P.inducedCharacter Θ_δ ν`, and the integrated
operator `∫_{⁰G} f(g) π_{δ,ν}(g) dμ(g)` is trace class with trace `∫_{⁰G} f Θ_ind dμ`. -/
def InducedCharacterDistributionStatement (R : RealReductiveGroup 𝔸 G) : Prop :=
  R.IsConnectedRealPoints →
  ∀ (P : ParabolicPair R) (δ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup)
    (ν : P.ComplexDual), P.IsBasicData δ ν →
  ∀ (μM : Measure P.zeroLevi.zeroGroup), μM.IsHaarMeasure →
  ∀ (χM : P.zeroLevi.splitComponent →* ℂˣ) (Θδ : P.zeroLevi.zeroGroup → ℂ),
    IsRegularCharacterFunction (R := P.zeroLevi) δ χM μM Θδ →
  ∀ (χ : R.splitComponent →* ℂˣ),
    (∀ (a : R.splitComponent) (x : (P.normalizedInduction δ ν).Space),
      (P.normalizedInduction δ ν).action (a : G) x = (↑((χ a)⁻¹) : ℂ) • x) →
  ∀ (μ : Measure R.zeroGroup), μ.IsHaarMeasure →
  ∀ f ∈ TestFunction R χ,
    Integrable (fun g : R.zeroGroup => f (g : G) * P.inducedCharacter Θδ ν g) μ ∧
      HasTraceOn (P.normalizedInduction δ ν).action R.zeroGroup μ f
        (∫ g : R.zeroGroup, f (g : G) * P.inducedCharacter Θδ ν g ∂μ)

/-- **Finitely many `MA`-classes in a regular `⁰G`-class.** Let `R` have connected real points
and `P` be a parabolic pair. For every regular `g ∈ ⁰G`, the `MA`-conjugacy classes of the
elements of `MA = P.leviSubgroup` that are `⁰G`-conjugate to `g` have a finite set of
representatives (`IsLeviClassRepresentatives`). -/
def LeviClassRepresentativesStatement (R : RealReductiveGroup 𝔸 G) : Prop :=
  R.IsConnectedRealPoints →
  ∀ (P : ParabolicPair R) (g : R.zeroGroup), R.IsRegular (g : G) →
    ∃ s : Finset P.leviSubgroup, P.IsLeviClassRepresentatives g s

/-- **The inducing character term is a class function on `MA`.** Let `R` have connected real
points, `P` a parabolic pair, `δ` a Hilbert representation of `M` and `Θ_δ` a regular character
function of `δ` on `⁰M` for a Haar measure of `⁰M`. Then for every `ν ∈ 𝔞_ℂ^*` the function
`z ↦ |D_{MA}(z)|^{1/2} Θ_δ(m) e^{ν(H)}` (`z = m exp H`) of `inducingCharacterTerm` is invariant
under conjugation by `MA = P.leviSubgroup`. -/
def InducingCharacterTermInvarianceStatement (R : RealReductiveGroup 𝔸 G) : Prop :=
  R.IsConnectedRealPoints →
  ∀ (P : ParabolicPair R) (δ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup)
    (μM : Measure P.zeroLevi.zeroGroup), μM.IsHaarMeasure →
  ∀ (χM : P.zeroLevi.splitComponent →* ℂˣ) (Θδ : P.zeroLevi.zeroGroup → ℂ),
    IsRegularCharacterFunction (R := P.zeroLevi) δ χM μM Θδ →
  ∀ (ν : P.ComplexDual) (x y : P.leviSubgroup),
    P.inducingCharacterTerm Θδ ν (y * x * y⁻¹) = P.inducingCharacterTerm Θδ ν x

/-- **The four parts imply `InducedCartanCharacterStatement`**: the nonvanishing of induced
representations, the induced character formula in distribution form, the finiteness of the
`MA`-classes in a regular `⁰G`-class and the invariance of the inducing character term, at the
same universes, imply the statement. -/
def InducedCartanCharacterReductionStatement (R : RealReductiveGroup 𝔸 G) : Prop :=
  NormalizedInductionNontrivialStatement.{u, v, w} R →
  InducedCharacterDistributionStatement.{u, v, w} R →
  LeviClassRepresentativesStatement.{u, v} R →
  InducingCharacterTermInvarianceStatement.{u, v, w} R →
    InducedCartanCharacterStatement.{u, v, w} R

end Langlands.RealReductive
