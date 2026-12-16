# Scalar extension and dilation for paired toral comparisons

[Ngô, *Le lemme fondamental pour les algèbres de Lie*](https://doi.org/10.1007/s10240-010-0026-7), Lemma 1.12.6, pp. 24–25, descends the split identification by a common outer twist. The opening of §4.18, p. 89, uses the identification after twisting by a line bundle. Compare [Halleck-Dubé, *The weighted fundamental lemma for non-split groups*](https://arxiv.org/abs/2611.26750v1), Proposition 17.5, p. 173. This module states two compatibilities needed to transport the split identifications, in `Langlands.Ngo.Nonstandard`.

For `ψ : Isogeny A B`, a **comparison over $R$** here is a pair of $R$-algebra isomorphisms
$$
 t_R:P_{B,R}\longrightarrow P_{A,R},\qquad
 c_R:C_{B,R}\longrightarrow C_{A,R}
$$
on [toral functions and invariants](ToralComparison.md) satisfying `IdentifiesLinear ψ t_R` and `RestrictsToInvariants A B t_R c_R`. Both statements quantify over given comparisons. The second lattice index $m_2$ alone suffices for the tests below because $m_2 X_B$ maps integrally into $X_A$.

## Changing coefficients

Let $S$ be a commutative algebra over a commutative ring $R$. Write $p_A,q_A$ for `toralScalarMap` and `invariantScalarMap` of [ToralScalarExtension](../ToralScalarExtension.md) from $R$ to $S$, and similarly for $B$. If $m_2$ is a unit in $S$, `ToralScalarComparisonStatement ψ R S` says that any comparisons over $R$ and $S$ satisfy
$$
 p_A t_R=t_S p_B,\qquad q_A c_R=c_S q_B.
$$
The first identity can be tested on linear functions of characters multiplied by $m_2$, cancelling in the target. The second follows by inclusion of invariants into the full algebra. The assertion concerns the canonical coefficient maps and imposes no flatness condition or tensor product description of the invariants.

## Dilating points

Take $R$ in the same universe as the two character lattices and suppose $m_2$ is a unit in $R$. For a comparison over $R$ let $\tau,\nu$ be the [induced isomorphisms](ToralSchemes.md). Given any [ToralDilation](../ToralDilation.md) structures on the two sides, `ToralDilationComparisonStatement ψ R` asserts
$$
 \tau(a\cdot x)=a\cdot\tau(x),\qquad \nu(a\cdot y)=a\cdot\nu(y)
$$
for every test scheme $T$ over $\operatorname{Spec} R$, every $a\in\mathbf G_m(T)$ and all $x\in\mathfrak t_A(T)$ and $y\in\mathfrak c_A(T)$.

The first formula reflects the linearity of the comparison on degree one, detectable after multiplying characters by $m_2$. For the second, compatibility of the actions with the quotient maps allows a check after pullback along $\mathbf G_m\times\mathfrak t_A\to\mathbf G_m\times\mathfrak c_A$. The corresponding map on functions is injective because it is inclusion of invariants extended by a Laurent variable. This reasoning avoids assuming that every quotient point lifts over its own test scheme.
