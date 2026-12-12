# Harish-Chandra's basic inequality for tempered characters

`Langlands.RealReductive.TemperedCharacterBasicInequalityStatement` states the
character bound for a linear real reductive group of inner type such that
`R.zeroGroup = ⊤`. It applies to every irreducible Hilbert representation
`π` satisfying `IsTempered R π μ` for a Haar measure `μ` and every regular
character function `Θ` for `π`, the trivial split character and `μ`. There
are nonnegative real constants `C,d` such that at **every** regular point

\[
  |D(x)|^{1/2}\,|\Theta(x)| \le C(1+\sigma(x))^d.
\]

Here `D` is `R.weylDiscriminant` and `σ` is `R.cartanLength`. The equality
`⁰G = G` makes unitarity on `⁰G` unitarity everywhere and the split component
trivial. Thus the trace identity in `IsRegularCharacterFunction` is tested
against all smooth compactly supported functions. The representation space
has its own universe parameter. There is no connectedness hypothesis.

## Derivation and scope

Wallach, *Real Reductive Groups I* (1988), §8.5.3, printed p. 314, observes
that the character of an irreducible tempered representation is tempered
as a distribution. Theorem 8.6.1 and Corollary 8.6.3, printed pp. 320–322,
give the polynomial estimate first on θ-stable Cartans and then on the
whole regular set for the representing function of a central, tempered,
`Z(𝔤)`-finite distribution. The latter passage uses the invariance of `D`
and a length comparison under conjugation. Enlarging the exponent to be
nonnegative preserves the bound since `σ ≥ 0`.

This statement specializes the distributional conclusion to characters,
using the Library's coefficient definition of temperedness. The passage
requires the coefficient estimates for `K`-finite vectors, the implication
from those estimates to temperedness of the trace distribution, and
centrality and finiteness under `Z(𝔤)` for the irreducible representation.
A locally integrable representative agreeing with `Θ` on tests agrees
almost everywhere. Continuity on the open regular set and positivity of
Haar measure on nonempty open sets then give equality there. These steps
are part of the mathematical content of this derived statement. This
module states the bound and supplies no proof.

The bound can be applied to `R.zeroReductive hI` after restriction of a
representation with scalar split action. Its conclusion only concerns
regular points and places no restriction on the values of a representative
at singular points.

Source `wallach-1988-real-reductive-groups-i`, SHA-256
`c021af2481d3ab479ab1cca0ae66e3e077fcfdec11b77df02b4b91cd31ba8dc9`.
