# The sign of a change of lift

Let $D$ be a `CoverDatum` over $K/F$ with algebraic χ-data. Write $[e,p]$
for the image of a sign $e$ and a lift $p$ in `D.DoubleCover`.
`VerticalCharacterStatement` asserts that there is a unique homomorphism
$\theta$ to $\mathbb C^\times$ satisfying `D.HasAlgebraicChiCharacter`.
It evaluates to $e\prod_O\chi_{\alpha_O}(p_O)$ on $[e,p]$, with one
representative of each signed orbit, and to $e$ on the central sign $e$.

The sign inclusion is injective. The class $[e,p]$ is trivial precisely
when $p$ lies above $1$ and the product of its quadratic norm signs times
$e$ equals $1$. Two classes project to the same point precisely when
one is the translate of the other by a unique sign.

This is the algebraic part of the presentation in T. Kaletha, *On L-embeddings
and double covers of tori over local fields*, Remark 3.1.3 and Definition
3.2.1. The χ-data restrict to the norm signs on the vertical coordinates.
This detects the relations and a change of lift in any nonempty fibre,
including for root tuples in a separable closure. There is no assertion of
surjectivity, continuity or existence of χ-data over an arbitrary extension.
