# The parts of the characters of induced representations on Cartan subgroups

`InducedCartanCharacterStatement R`, item S14.6 of the
[real reductive groups design](../../../notes/representation/real-reductive-groups-design.md),
gives the values of a regular character `Θ` of the normalized induced representation
`π_{δ,ν} = P.normalizedInduction δ ν` of basic data `(δ, ν)` on the θ-stable Cartan subgroups of
`⁰G` that lie in `MA = P.leviSubgroup`. Its page explains the notation. The module
`InducedCartanCharacterReductionStatement` defines the induced class function `Θ_ind` and
states four propositions about `R`. `InducedCartanCharacterReductionStatement R` says that the
four together imply the statement. The module states the four propositions and the implication;
it proves none of them.

## The induced class function

`P.inducedCharacter Θ_δ ν : ⁰G → ℂ` is defined as follows. Let `g ∈ ⁰G` be regular
(`R.IsRegular`). Suppose the `MA`-conjugacy classes of the elements of `MA` that are
`⁰G`-conjugate to `g` have a finite set of representatives (`IsLeviClassRepresentatives`). Then
the value at `g` is

`Θ_ind(g) = |D_G(g)|^{-1/2} Σ_{x ∈ s} |D_{MA}(x)|^{1/2} (Θ_δ ⊗ e^ν)(x)`,

where the terms are `inducingCharacterTerm` and `s` is one such set, chosen by
`Classical.choose`. Elsewhere the value is `0`. Three properties follow from the definition:

* If no `⁰G`-conjugate of a regular `g` lies in `MA`, the only set of representatives is the
  empty set, so `Θ_ind(g) = 0`.
* The sets of representatives for `g` and for `y g y⁻¹` (`y ∈ ⁰G`) are the same, since the two
  elements have the same `⁰G`-conjugates.
* If the terms are invariant under conjugation by `MA`, two sets of representatives give the
  same sum. Each element of one set is `MA`-conjugate to exactly one element of the other, and
  this correspondence is a bijection. In that case `Θ_ind` does not depend on the choice, and
  it is invariant under conjugation by `⁰G` at the regular points (`D_G` is invariant under
  conjugation).

### Where the formula comes from

The definition is derived from Knapp 1986, §X.3. It is not the printed formula (10.27). The
derivation below uses absolute values: Knapp's signs `s` and `ε_R` and the factor
`ξ_δ e^{-ρ} ξ_{-δ_M}` of Lemma 10.17 combine with the Weyl denominators into the absolute values
`|D|^{1/2}`. The derivation is written in Knapp's setting, a connected semisimple group, where
`G = ⁰G`. The passage to the slice `⁰G` of a reductive group is described under the second
part below. Since `A_G` is central, conjugation by `G` and by `⁰G` agree. Let
`H_1, …, H_r` be representatives of the conjugacy classes of θ-stable Cartan subgroups of `MA`.
Each `H_j` is also a Cartan subgroup of `G`. For a test function `f`, let
`F_f(h) = |D_G(h)|^{1/2} ∫_{G/H_j} f(y h y⁻¹) dẏ` be its orbital integral on `H_j`, and put
`φ_j(h) = |D_{MA}(h)|^{1/2} (Θ_δ ⊗ e^ν)(h)` for `h ∈ H_j`.

1. *Knapp's computation.* (10.26), printed p. 350, together with Lemma 10.17, printed p. 351,
   which relates the orbital integrals of `f` on `⁰G` to those of its restriction `f^{(S)}` to
   `MA`, gives `tr π_{δ,ν}(f) = Σ_j |W(H_j : MA)|^{-1} ∫_{H_j} φ_j(h) F_f(h) dh`.
2. *Termwise Weyl average.* `F_f` is invariant under the Weyl group `W(H_j : G)`, which
   preserves the Haar measure of `H_j`, and `φ_j` is invariant under `W(H_j : MA)`. Averaging
   the `j`-th integral over `W(H_j : G)` therefore gives
   `|W(H_j : G)|^{-1} ∫_{H_j} (Σ_w φ_j(w h)) F_f(h) dh`, where `w` runs over a set of
   representatives of the cosets `W(H_j : MA) w` in `W(H_j : G)`. The whole product `φ_j` is
   moved by `w`, the factor `|D_{MA}|^{1/2}` together with the inducing character.
3. *Grouping.* As printed p. 353 prescribes, the `H_j` that are conjugate to the same
   Cartan subgroup `T` of `G` are grouped together and moved to `T` by conjugation. The
   Weyl integration formula on `G` writes `∫ f Θ` as
   `Σ_T |W(T : G)|^{-1} ∫_T |D_G(h)|^{1/2} Θ(h) F_f(h) dh`. Comparing the two expressions,
   `|D_G(h)|^{1/2}` times the density at a regular `h ∈ T` is the sum over these `j` and `w` of
   `φ_j(w h_j)`, where `h_j ∈ H_j` is the conjugate of `h`.

Knapp's (10.27), printed p. 352, instead puts the relative denominator `(ε_R D)^{G/MA}_j(h)`
outside the sum over the cosets, on the ground that it is invariant under all of
`W(H_j : G)`. That invariance fails in general. Take `G = SL₃(ℝ)` with the block
upper-triangular parabolic of type (2,1), the diagonal Cartan subgroup, and
`h = diag(4, 1, 1/4)`. All roots are real, and the factor
`e^{ρ} ξ_{-δ} ξ_{δ_M}` of the relative denominator is `1`. The absolute value of the Weyl
denominator of `MA` is `|a₁ − a₂| / √(a₁ a₂)`. It is `3/2` at `h` and `15/4` at the Weyl
translate `diag(4, 1/4, 1)`. That of `G` is `135/16` at both. So the relative denominator is
`45/8` at `h` and `9/4` at the translate, and the same mismatch holds near `h`. In the
derivation above the relative factor `|D_G|^{1/2} / |D_{MA}|^{1/2}` is evaluated at the Weyl
translate `w h`, together with the inducing character. Since `|D_G(w h)| = |D_G(h)|`, this
gives the factor `|D_G(h)|^{-1/2}` outside and the terms `|D_{MA}(w h)|^{1/2}` inside the sum,
as in the definition.

*Distinct classes and Weyl cosets.* The definition sums over distinct `MA`-classes, not over
cosets. Let `h ∈ T` be regular and `x ∈ MA` be `⁰G`-conjugate to `h`. The centralizer of `x` in
`𝔤` is a Cartan subalgebra containing `𝔞`, so `x` lies in a Cartan subgroup of `MA`, which is
`MA`-conjugate to exactly one `H_j`. The points of `H_j` that are `⁰G`-conjugate to `h` form
one orbit `W(H_j : G) h_j`. Their `MA`-classes are the `W(H_j : MA)`-orbits in it. Suppose the
stabilizer of `h_j` in `W(H_j : G)` is trivial. Then these orbits correspond bijectively to
the cosets, and the sum over the classes equals the sum over cosets in step 2. Within each
Cartan subgroup, the points with a nontrivial stabilizer form a null set. A nontrivial element
of the Weyl group acts nontrivially on the Lie algebra of the Cartan subgroup, so its fixed
points form a closed subgroup of lower dimension. At those points the two sums can differ.
For `G = PGL₂(ℂ)` with the upper triangular parabolic, take the trivial inducing character and
`ν = 0`. The point `t = −1` of the diagonal Cartan subgroup is regular and fixed by the
nontrivial Weyl element. The distinct-class sum gives `Θ_ind(−1) = 1/4`, while the values
nearby tend to `1/2`. So `Θ_ind` is a density of the character almost everywhere. On the
exceptional null set it keeps the values of the definition. This is all that the distribution
identity and the almost-everywhere conclusions of `InducedCartanCharacterStatement` use.

## The four parts

All four propositions assume that `R` has connected real points (`IsConnectedRealPoints`), the
scope of `InducedCartanCharacterStatement`.

* `NormalizedInductionNontrivialStatement R`: for every parabolic pair `P`, every Hilbert
  representation `σ` of `M` on a nonzero space and every `ν ∈ 𝔞_ℂ^*`, the space of
  `P.normalizedInduction σ ν` is nonzero. A nonzero smooth vector `F` with
  `F(g m a n) = a^{-(ν+ρ)} σ(m)⁻¹ F(g)` is obtained by averaging: for a smooth compactly
  supported `φ` on `G` and `v ∈ σ`, put `F(g) = ∫_{MAN} φ(g m a n) a^{ν+ρ} σ(m) v`, and take
  `φ` concentrated near `1`.
* `InducedCharacterDistributionStatement R`: for basic data `(δ, ν)`, a regular character
  function `Θ_δ` of `δ` on `⁰M` for a Haar measure of `⁰M`, a character `χ` of `A_G` by whose
  inverse `A_G` acts on `π_{δ,ν}`, a Haar measure `μ` of `⁰G` and every test function
  `f ∈ C_c^∞(G, χ)` (`TestFunction R χ`), the function `f Θ_ind` on `⁰G` is `μ`-integrable, and
  the operator `∫_{⁰G} f(g) π_{δ,ν}(g) dμ(g)` is trace class with trace `∫_{⁰G} f Θ_ind dμ`
  (`HasTraceOn`). This is a derived form of the induced character formula of Knapp 1986, §X.3.
  Two separate arguments of Knapp's enter.

  - *The trace.* The trace is computed in the compact picture by the integration formula
    `G = KMAN` and Fubini, (10.20)–(10.23), printed pp. 347–349. It is written on the Cartan
    subgroups of `MA` by the Weyl integration formula on `MA`, (10.26), printed p. 350, and
    Lemma 10.17, printed p. 351. The Weyl average and the grouping of printed p. 353 of the
    previous section turn it into `∫ f Θ_ind`.
  - *Local integrability.* Knapp treats the integrability of the resulting function separately,
    printed pp. 353–354. Lemma 10.20 says that the orbital integrals of a bounded compactly
    supported function are bounded and compactly supported on each Cartan subgroup; Knapp
    states it there and returns to its proof in §11.6. Proposition 10.21 then makes a
    `W(T : G)`-invariant function `Θ_T` on each Cartan subgroup `T`, with `|D_G|^{1/2} Θ_T`
    locally integrable on `T`, into a locally integrable function on `G`. For `Θ_ind`, the
    function `|D_G|^{1/2} Θ_ind` on a Cartan subgroup is a finite sum of the terms. Their local
    integrability on the Cartan subgroups of `MA` comes from that of `|D_M|^{1/2} Θ_δ` on the
    Cartan subgroups of `M`. That holds for the discrete series and limits of discrete series
    that basic data provide, since Harish-Chandra showed that `|D_M|^{1/2} Θ_δ` is locally
    bounded.

  *Scope.* Knapp works with a topologically connected linear semisimple group (printed p. 347)
  and test functions in `C_c^∞(G)`, and passes over a possible disconnectedness of `M` (printed
  p. 350). The proposition here concerns the real points of a connected reductive group
  (`IsConnectedRealPoints`). This group, its `M` and its `MA` may be topologically
  disconnected. The proposition is stated on the slice `⁰G` with a Haar measure of `⁰G`, for
  test functions in `C_c^∞(G, χ)`, which transform under the split component `A_G` by `χ`. The
  same two arguments apply. `A_G` is central and acts on `π_{δ,ν}` through `χ⁻¹`, so the
  integrals over `G` in (10.20)–(10.23) become integrals over `⁰G`. The Weyl integration
  formulas are those of `⁰G` (`WeylIntegrationStatement`, proved in the Library for connected
  real points) and of `MA`, with the Weyl groups of the possibly disconnected groups. The sums
  over Cartan subgroups and over Weyl cosets account for all components.
* `LeviClassRepresentativesStatement R`: for every parabolic pair `P` and every regular
  `g ∈ ⁰G`, the `MA`-conjugacy classes of the elements of `MA` that are `⁰G`-conjugate to `g`
  have a finite set of representatives. If `x ∈ MA` is regular and `⁰G`-conjugate to `g`, the
  centralizer of `x` in `𝔤` is a Cartan subalgebra containing `𝔞`, hence a Cartan subalgebra
  of `𝔷_𝔤(𝔞)`. There are finitely many `MA`-conjugacy classes of these. Within one class, the
  elements of a fixed Cartan subgroup that are `⁰G`-conjugate to `g` form one orbit of its Weyl
  group, which is finite. This is the finiteness behind the sums over Weyl cosets and over the
  Cartan subgroups of `MA` in the previous section (Knapp, printed pp. 352–353).
* `InducingCharacterTermInvarianceStatement R`: for every parabolic pair `P`, every Hilbert
  representation `δ` of `M` with a regular character function `Θ_δ` on `⁰M` for a Haar measure
  of `⁰M`, every `ν` and all `x, y ∈ MA`, the term at `y x y⁻¹` equals the term at `x`. Write
  `x = m exp H` with `m ∈ M`, `H ∈ 𝔞`. Then `exp H` is central in `MA`, so
  `y x y⁻¹ = (y m y⁻¹) exp H` with `y m y⁻¹ ∈ M`. Moreover `D_{MA}` is invariant under
  conjugation, and `D_{MA}(x) = D_M(m)` because `Ad(x)` is `Ad(m)` on `𝔪` and the identity on
  `𝔞`. So the term vanishes at both points unless `m` is regular in `M`. At the regular points
  of `M` a regular character is invariant under conjugation by `M`: the trace of
  `δ(f(y · y⁻¹))` is that of `δ(f)`, and conjugation by `M` preserves the Haar measure of
  `⁰M = M`. This is the invariance of the terms that the design note records under item S14.6.

`InducedCartanCharacterReductionStatement R` is the implication from these four propositions
(at the universes `u`, `v`, `w` of the statement; the finiteness statement involves only `u`,
`v`) to `InducedCartanCharacterStatement R`.

## How the parts imply the statement

This section describes a proof of the implication. The module does not contain it.

1. *The character `χ` is continuous.* `δ` is irreducible, so its space is nonzero. By the
   first part, the space of `π_{δ,ν}` contains some `x ≠ 0`. The map
   `a ↦ π_{δ,ν}(a) x = χ(a)⁻¹ x` is continuous on `A_G`.
2. *`Θ = Θ_ind` almost everywhere on `⁰G`.* `χ` is continuous, so every smooth compactly
   supported function on `⁰G` (for the exponential charts of `⁰G`) extends to a test function in
   `C_c^∞(G, χ)` (module `ZeroGroupTestFunction`). For each such `f`, `∫ f Θ dμ` and
   `∫ f Θ_ind dμ` are traces of the same operator, by the second part, so they are equal
   (`HasTraceUniqueStatement`). Bump functions show that `Θ` and `Θ_ind` are locally
   integrable. Smooth compactly supported functions on a manifold separate locally integrable
   functions (Mathlib's `ae_eq_of_integral_contMDiff_smul_eq`).
3. *Passage to a Cartan subgroup `H'`.* The set `N` of the regular `g` with
   `Θ(g) ≠ Θ_ind(g)` is `μ`-null. Apply the Weyl integration formula on `⁰G`
   (`WeylIntegrationStatement`, proved for connected real points) to the indicator of a
   measurable null set containing `N`, with a family of representatives of the Cartan subgroups
   (`CartanSubgroupStatement`) that contains `H'`. For `μ_{H'}`-almost every regular `h ∈ H'`,
   the orbital integral of this indicator then vanishes. Suppose `h` is regular and
   `Θ(h) ≠ Θ_ind(h)`. `Θ` is continuous on the open regular set and `Θ_ind` is invariant under
   conjugation, by the fourth part. So `Θ(x⁻¹ h x) ≠ Θ_ind(x⁻¹ h x)` for all `x` in a
   neighbourhood of `1`, and the orbital integral at `h` is positive. Hence `Θ = Θ_ind` almost
   everywhere on the regular points of `H'`.
4. *The conclusions.* Part (a) follows from step 2 and the vanishing of `Θ_ind` at the regular
   points with no conjugate in `MA`. For part (b), the third part gives a set of
   representatives. For every such set `s`,
   `|D_G(h)|^{1/2} Θ(h) = |D_G(h)|^{1/2} Θ_ind(h) = Σ_{x ∈ s} |D_{MA}(x)|^{1/2} (Θ_δ ⊗ e^ν)(x)`
   by step 3 and the fourth part.

## Sources

- A. W. Knapp, *Representation Theory of Semisimple Groups: An Overview Based on Examples*,
  Princeton University Press, 1986: Ch. VII, §1, (7.2), printed p. 168 (the induced
  representation); §X.3, (10.20)–(10.26), printed pp. 347–350, and Lemma 10.17, printed
  p. 351 (the trace computation); (10.27), printed p. 352; the grouping of the Cartan
  subgroups of `MA`, Proposition 10.19, Lemma 10.20 and Proposition 10.21, printed
  pp. 353–354 (local integrability). Knapp's setting is a connected linear semisimple group,
  printed p. 347.

The induced class function and the four propositions are derived. The density is obtained from
(10.26) and Lemma 10.17 by a termwise Weyl average, followed by the grouping of printed p. 353.
It is not the printed (10.27), whose relative denominator outside the coset sum would have to
be evaluated at the Weyl translates. The sum runs over distinct `MA`-classes, which agrees with
the Weyl coset sum off a null set. The distribution identity extends Knapp's setting to the
slice `⁰G` of the real points of a connected reductive group, as described under the second
part. The split into four statements, the choice-based definition of `Θ_ind` and the passage
from the distribution identity to values on a Cartan subgroup through
`WeylIntegrationStatement` belong to this Library's formulation.
