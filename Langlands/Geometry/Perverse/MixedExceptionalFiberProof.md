# Finite exceptional fibres and proper direct image

The theorem `mixedExceptionalFiber` proves
[`MixedExceptionalFiberStatement`](MixedExceptionalFiber.md). It applies
the finite-complement argument of Deligne, *La conjecture de Weil. II*,
§6.1.8, pp. 244–245, after triangle (2), on a neighbourhood of a single
point of the base.

## The largest open of mixedness

Let $X$ be separated of finite type over the finite base field. The
points at which $K$ has a mixed neighbourhood form an open $U$, since
every witnessing neighbourhood lies entirely in this set. Thus the
exceptional set $E(K)=X\setminus U$ is closed. By
[`mixedLocality`](MixedLocalityProof.md), it is empty exactly when $K$
is mixed on $X$.

The lemma `mixedOnOpen` applies locality on $U$ itself, which is again
separated of finite type. For each point of $U$, pull a witnessing
neighbourhood back to $U$. The restriction of $K|_U$ there is mixed by
`mixed_of_range_subset` and compatibility of pullback with composition.
Hence $K|_U$ is mixed.

## Shrinking the base

Suppose $f:X\to Y$ is proper, $Rf_!K$ is mixed on a neighbourhood $W$
of $y\in Y$, and $E(K)\cap f^{-1}(y)$ is finite as a set of points.
Give $E(K)$ its reduced closed subscheme structure $i:Z\hookrightarrow X$.
Since $i$ is injective on points, $g=f\circ i$ has finite fibre over $y$.
Properness of $g$ and the neighbourhood theorem
`exists_isFinite_morphismRestrict_of_finite_preimage_singleton` give an
open $T$ about $y$ over which $g$ is finite.

Set $V=T\cap W$. The lemma `restrictFiniteSmaller` identifies $g|_V$ as
the base change of $g|_T$ along $V\hookrightarrow T$ by cancelling the
pullback square for restriction to $T$ from the one for restriction to
$V$. Thus $g|_V$ is finite. This is the only finiteness needed for the
closed complement in the next step.

On $B=f^{-1}V$, the open $B\cap U$ and the restriction of $i$ have
complementary images by `restrictCompl`. The complex $K|_B$ is mixed on
$B\cap U$ by pullback from $U$. Base change for compact direct image gives
$$
R(f|_V)_!(K|_B)\simeq (Rf_!K)|_V,
$$
which is mixed since $V\subseteq W$. The criterion
[`mixedFiniteComplement`](MixedFiniteComplementProof.md) now gives
mixedness on all of $B$. This proves `mixedOverFiber`.

## The generic fibre of the dual

If $Y$ is integral with generic point $\eta$ and $K$ is mixed, then
$Rf_!K$ is mixed by [`weilMixed`](WeilMixedProof.md). Its dual is mixed
near $\eta$ by `mixedLocality`. Proper comparison and Verdier duality give
$D_YRf_!K\simeq Rf_*D_XK\simeq Rf_!D_XK$. If the exceptional fibre of
$D_XK$ over $\eta$ is finite, `mixedOverFiber` therefore gives an open
$V$ about $\eta$ on whose inverse image $D_XK$ is mixed. Every point
over $\eta$ has this mixed neighbourhood, so $\eta\notin f(E(D_XK))$.
