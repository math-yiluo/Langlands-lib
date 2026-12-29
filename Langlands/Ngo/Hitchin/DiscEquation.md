# A single equation on the finite cover of a disc

Let $d$ be a coordinate disc on a smooth geometrically connected integral
curve $X$ over a field $k$. For a finite morphism $p:Z\to X$ and an
invertible ideal $I$ on $Z$, `NeutralKernel.Support.Disc.equation` gives
one generator of the extended ideal on
$$
T=\operatorname{Spec} k[[z]]\times_X Z.
$$
This is the geometric input for the [point parameter](DiscParameter.md).
It works on the entire scheme $T$, even if several points of $Z$ lie
above the centre.

First, `flat_disc` proves flatness of the map from the disc to $X$.
For each open neighbourhood of the generic point of $X$, pull it back
to the curve after the identity field extension. The projection is an
isomorphism, so the new open is nonempty. By
[`FormalDisc.extend_preimage_ne_bot`](DiscDominance.md) the extended disc
meets it. Projecting back gives a point of the original disc mapping into
the given open. The generic point of the disc then maps there as well by
specialization. Its image must be the generic point of $X$, so the
[smooth curve flatness criterion](../../AlgebraicGeometry/CurveFinitePullbackDegree.md)
applies.

The projection $T\to Z$ is flat by base change. Thus the extended ideal
is still invertible. The other projection is finite, so $T$ is affine
and its underlying space is finite because $\operatorname{Spec} k[[z]]$
has only two points. In particular $R=\Gamma(T,\mathcal O_T)$ has only
finitely many maximal ideals.

The private lemma `principal` applies triviality of the Picard group of
this semilocal ring. The module of sections of the ideal line is invertible,
so there is a linear isomorphism $e$ from it to $R$. Take the image of
$e^{-1}(1)$ under the ideal inclusion as the equation $t$. Each section
$s$ is $e(s)e^{-1}(1)$, and conversely every multiple of $t$ comes from a
section. This gives the ideal $(t)$ on global sections and hence equality
of ideal sheaves by affineness.
