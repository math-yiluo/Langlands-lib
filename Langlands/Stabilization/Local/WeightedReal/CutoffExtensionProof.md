# Proof of the height cutoff extension criterion

`cutoffExtension` proves `CutoffExtensionStatement` of
`Langlands.Stabilization.Local.WeightedReal.CutoffExtension`. That criterion
is derived from the cutoff formula and the product topology of Mœglin and
Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1 (2016),
V.1.2, printed pp. 468–469. The notation here is $j$ for the inclusion
`includeCompactTest` of compact tests into almost compact tests,
$T_bf=(b\circ H)f$ for the cutoff coordinate `cutoffFamily E V H f b`, and
$M_b=T_b\circ j$ for `multiplyByCutoff`. The argument uses scalar functions
only and introduces no measure normalization. The proof follows the
description of zero neighborhoods on p. 469: only finitely many cutoff
coordinates need to be controlled.

## Continuity of the inclusion

The first four lemmas unpack the locally convex topology `testTopology`,
defined as the infimum of the locally convex vector topologies over
$\mathbb R$ that make extension by zero from every open chart continuous.
`testTopology_addGroup`, `testTopology_smul` and `testTopology_locallyConvex`
show that the infimum is again an additive topological group with continuous
real scalar multiplication and is locally convex. `continuous_extend_chart`
shows that each extension from a chart is continuous into it.

`continuous_multiplyByCutoff` proves that $M_b$ is continuous. The induced
topology along $M_b$ is again a locally convex vector topology, so it suffices
to show that $M_b$ composed with each extension from an open chart is
continuous. By Mathlib's `TestFunction.continuous_iff_continuous_comp`, this
reduces to tests supported in a fixed compact set $K$ inside the chart target.
In chart coordinates the function $v=b\circ H\circ e^{-1}$ is smooth on the
target. `Langlands.Analysis.exists_contDiff_cutoff_smul` provides a smooth
$a$ with $a=1$ on $K$ for which $a\,v$ is smooth on the whole model space.
Mathlib's `TestFunction.bilinLeftCLM` makes multiplication by $a\,v$ a
continuous linear map of the test space of the chart target. For a test $g$
supported in $K$, extension by zero of $g\cdot a v$ equals $b\circ H$ times
the extension of $g$: both sides vanish off the chart source and off the
preimage of $K$, and on that preimage $a=1$ and $v\circ e=b\circ H$. Hence
$M_b$ composed with the chart extension is continuous.

`continuous_includeCompactTest` then follows because the topology on almost
compact tests is induced from the product of the test spaces over all
cutoffs, and every coordinate $T_b\circ j=M_b$ of $j$ is continuous.

## A single cutoff for a neighborhood

`exists_height_cutoff_on` constructs a smooth compactly supported height test
equal to one on a given compact set $K\subseteq A$. It enlarges $K$ to a
compact set $L$ with $K$ in the interior of $L$ (the height manifold is
locally compact). Mathlib's `exists_contMDiff_support_eq_eq_one_iff` gives a
real smooth function with support the interior of $L$ that equals one exactly
on $K$. Its support is closed inside $L$, hence compact, and its complex
values give the required test.

`exists_cutoff_remainder_mem` takes a neighborhood $U$ of an almost compact
test $f$. Since the topology is induced from a product, finitely many
coordinates $T_c$, $c\in s$, together with neighborhoods $W_c$ of
$T_cf$ suffice to guarantee membership in $U$. Take $b$ equal to one on the
union of the closed supports of the $c\in s$. Then $c\,b=c$ on the height
space, so $T_c(jT_bg)=T_cg$ for each $c\in s$ and every $g$. Therefore
\[
             f+(g-jT_bg)\in U\qquad\text{for every } g .
\]
`denseRange_includeCompactTest` takes $g=-f$: the compact test $jT_bf$ lies
in $U$, so the image of $j$ is dense.

## Continuous extensions

`exists_cutoff_preserving_form` treats a continuous linear form $L$ on almost
compact tests. Apply the previous lemma with $f=0$ and the open neighborhood
$U=L^{-1}(\mathbb C\setminus\{1\})$ of zero. It gives a cutoff $b$ with
$L(g-jT_bg)\ne1$ for every $g$. If $d=L(g-jT_bg)$ were nonzero, then
replacing $g$ by $d^{-1}g$ would give the excluded value one. Hence
$L(jT_bg)=L(g)$ for every $g$.

In `cutoffExtension`, the forward direction applies this to the extension
$L$ of $\ell$: for compact $f$, $\ell(M_bf)=L(jT_bjf)=L(jf)=\ell(f)$.
Conversely, given $b$ with $\ell\circ M_b=\ell$, the form $L=\ell\circ T_b$ is
continuous, being the composite of $\ell$ with a coordinate of the inducing
map, and $L\circ j=\ell\circ M_b=\ell$. Two continuous extensions agree on the
dense image of $j$, and the complex numbers are Hausdorff, so they agree
everywhere. This gives the uniqueness.

The auxiliary lemmas assume only what they use, and `cutoffExtension` assumes
the full hypotheses of `CutoffExtensionStatement`. Second countability of $A$
enters through the σ-compactness required by Mathlib's smooth Urysohn lemma
in `exists_height_cutoff_on`. No auxiliary lemma assumes second countability
of $X$.
