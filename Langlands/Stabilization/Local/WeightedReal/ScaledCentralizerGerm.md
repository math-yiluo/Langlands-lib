# Real correction coefficients from the scaled pole calculation

`ScaledCentralizerGermStatement` connects the construction of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1 (2016), II.1.8,
pp. 206–207 (5)–(6) and the following descent, to the entries in V.6.2,
p. 567 (4). It uses the projected coefficients of II.1.9, pp. 209–211 (3),
and the logarithmic functions of V.6.1, pp. 564–565.

## Root spaces and hypotheses

In compatible Euclidean coordinates let $S$ be the absolute roots of the
neutral centralizer, $A$ the space of the connected centre of its Levi over
a splitting field, and $b\subseteq A$ the space of the split component.
Use the common realization of `Weighted.centralizerProduct`, with the
ambient root system $R$ in $b$ and the initial Levi space $a$ in $b$.
Restriction means orthogonal projection. Write $U$ for the ordinary roots
obtained from $S$ by successive restriction to $A$ and $b$, removing zero
and repetitions at each step. Write $T$ for the result of the same
operations on the roots $B(\alpha)^{-1}\alpha$.

`RootsOnAmbientRays R a U` requires each nonzero restriction of $U$ to $a$
to be a positive rational multiple of a restriction of $R$. This ordinary
geometric input and positivity of the rational $B(\alpha)$ suffice for the
same conclusion about $T$ on every $L\le a$. The calculation uses only
this part of the conditions on a system of functions.

For every scaled restriction to $A$, `SplitRhoModel` gives the Levi inclusion,
root groups and rank-one pole tests in the auxiliary group of II.1.8 (5).
Each test coroot must lie on its ordinary root line. The assertion concerns
the calculation for these inputs. It does not construct the groups or
establish that particular tests realize geometric pole orders.

## Conclusion

Use `scaledRho` at $u$ for $\rho$, including both the subtraction of the
higher multiples and descent to $b$. The vectors $\rho(\delta)$ are
multiples of $\delta$. For a regular height $H$ of V.6.1 the projection
$H_L$ avoids all nonzero restrictions of $T$ to each intermediate Levi
space $L$. `IsCentralizerTable` records the equalities
\[
 r(L,J)(H)=r_L^J(\gamma,\exp(H_L),B)\qquad(J\le L\le a)
\]
for the chamber values `centralizerLeviValue` on the Levi interval. Here
indices are split spaces in reverse order of Levi inclusion. The base for
$\beta$ is $|\exp\langle\beta,H_L\rangle-\exp(-\langle\beta,H_L\rangle)|$
with half the imaginary spectral parameter. The conclusion gives a table
in `logFunctions R a` with diagonal one. Entries outside the interval do
not enter (4). Equality with the values for induced orbit representatives
in V.6.2 (3) is a separate assertion.
