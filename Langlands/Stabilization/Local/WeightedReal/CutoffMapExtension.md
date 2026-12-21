# Extending a map by separate height cutoffs

`CutoffMapExtensionStatement` isolates the functional analysis in the
last paragraph of the proof of Mœglin–Waldspurger, *Stabilisation de
la formule des traces tordue*, vol. 1, V.1.2, printed p. 473 (PDF
p. 500). The test spaces and their topologies are those of
`WeightedReal.AlmostCompact`, from pp. 468–469.

Write $D(X)$ for smooth compact tests and $D_{ac}(X)$ for the almost
compact tests for a smooth height $H:X\to A$. Let $T:D(X)\to Z$ be
continuous and complex linear. Suppose $e:Z\to Q^B$ is a linear closed
embedding for the product topology, with $Q$ Hausdorff. For each
$i\in B$ require a cutoff $b\in D(A)$ with

$$
e(T((b\circ H)f))_i=e(T(f))_i\qquad(f\in D(X)).
$$

Then $T$ has a unique continuous linear extension $L:D_{ac}(X)\to Z$.
For every such pair $i,b$ the formula is

$$
e(L(f))_i=e(T((b\circ H)f))_i\qquad(f\in D_{ac}(X)).
$$

In particular the source cutoff can vary with the target coordinate,
and its choice does not affect the value. Closedness of the image of
$e$ and density of compact tests permit the coordinates to be assembled
without a completeness assumption on $Z$.

On p. 473 the target is the almost compact invariant quotient on the
Levi. The intended embedding is the family of target cutoffs, as in
`quotientCutoffs` of `WeightedReal.CutoffQuotient`. The coordinate
$i$ there is a compact smooth cutoff on the Levi height space, and the
source cutoff is one on the projection of its support. This gives the
formula for $\phi_{\tilde M,i}$ once the compact-test map and its
localization identity have been established. The lemma covers only
the extension step. It uses scalar height multiplication, with no
change of measures or Fourier normalization.
