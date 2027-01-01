# Regular transfer on two Jordan slices

This is a reduction for James Arthur, *A stable trace formula II. Global
descent formulas*, §4, (4.1) and Lemma 4.2, pp. 54–57, (4.6)–(4.7).
It uses simultaneous regular germs in the ordinary and endoscopic groups.
The normalization is that of the basis orbital forms in `JordanGerms`.

For each regular endoscopic sample $a$, `RegularFibres` gives a finite
set of ordinary samples $b$. Each such sample contains the ambient regular
argument and the argument in the connected centralizer. `shrinks` requires
all these arguments eventually to lie in any given ordinary germ as $a$
approaches the endoscopic slice origin. The three arrays of local factors
are related on this family by two input identities, both on **regular**
points. The ambient factors are the translated centralizer factors times
the local quotient functions. The translated factors are the unshifted
ones times the central character values. `tendsto_ratio` computes the
limit of the ratio of products on a branch with eventually nonzero
denominator. It does not require the existence of such a branch.

`Above` and `Below` specify the two regular transfer expansions as sums of
ordinary orbital forms against products of the respective factors. The
first uses a test localized so the displayed ordinary slice suffices. The
second is expressed on the chosen descendant tests, so passing to them
from auxiliary central data is part of realizing that expansion.

`regular` uses `shrinks` to replace all ordinary orbital forms at once by
their matching descendant values. Multiply the local identities, cancel
the central product, and factor the remaining multiplier out of the sum.
`singular` obtains the cancellation from `CentralMultiplier.cancel` under
boundedness and unramified evaluation, then applies `SliceMultiplier.Acts.transport`
for a derived stable unipotent label. Thus the singular evaluation at the
ambient stable Jordan coordinate is the descendant evaluation times the
product limit. This uses the stable germ transport and the existence of
the multiplied descendant test. The argument leaves realization of the
regular data and expansions as hypotheses and allows empty regular fibres.
