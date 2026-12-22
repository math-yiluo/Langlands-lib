# Infinitesimal-character contributions at a fixed radius

Arthur, *A stable trace formula III*, §4, p. 44, groups the discrete terms at a given radius by their archimedean infinitesimal characters. The construction here uses the ordinary discrete system and allows explicit maps $c_i$ from the component characters into a common set $\Omega$. For Arthur's indexing these maps must implement the identifications with the common orbit parameters. The results hold for any such grouping and do not construct the identifications.

`InfChar D i` is the type of enveloping-centre characters for the archimedean model of component $i$. Every tagged class $\pi$ of the support at $t$ has an `infinitesimal` character from its radius condition. `has_infinitesimal` records the actual action on smooth vectors and `radius_infinitesimal` its radius in the chosen frame. The `fibre` of $\omega$ consists of tagged classes admitting a character with image $\omega$. Uniqueness of the infinitesimal character gives `mem_fibre`, which identifies membership for classes of the support with equality of their `label` to $\omega$.

`slice` restricts the projected discrete trace to this fibre. If the level test $g$ satisfies the translate estimates at $t$, then
$$
\operatorname{discreteAt}(D,L,t,g)=\sum_{\omega\in\Omega}\operatorname{slice}(c,L,t,g,\omega)
$$
with absolute convergence. The proof of `hasSum_slice` identifies the disjoint union of the fibres in the support with the support itself. It regroups the character expansion by this equivalence and uses `selected_expansion` in each fibre. If a common radius function agrees with each component radius, a fibre of any other radius is empty in the support and its contribution is zero.

Suppose the archimedean operators satisfy `ScalarLaw` with scalar $b(\omega)$ on the classes of label $\omega$. For an ambient tuple $f$ write $g_n=\operatorname{transform}_L(P,n)f$. Under the estimates at $g_0$ and $g_n$, the character power law and uniqueness of the sum give
$$
\operatorname{slice}(c,L,t,g_n,\omega)=b(\omega)^n\operatorname{slice}(c,L,t,g_0,\omega).
$$
Hence `slice_support` preserves any bound on the initial support, including zeros caused by cancellation. This is the multiplier aspect of the support question in Lemma 4.1. A bound on the real parts in the initial support still requires a separate argument.

If the estimates hold at every exponent, $b(\omega)=1$ and $|b(\kappa)|<1$ for each other parameter with nonzero initial contribution, `slice_limit` recovers the contribution of $\omega$ as the limit of the discrete traces at $g_n$. The summable majorant is the absolute value of the initial series over parameters. This conclusion uses no bound on the multiplier at parameters with zero initial contribution.
