# Detecting descent with coordinate values

`affineValues` proves `AffineValuesStatement`, which is stated in
`Langlands.GroupScheme.Torus.AffineValues`. Each of its four parts is a
private lemma of this file.

**Global sections.** The lemma `spec_range` says that composing an affine
point with an isomorphism of affine targets does not change the range of its
ring map. For a ring map $f:A\to B$ and an isomorphism
$e:\operatorname{Spec}A\cong\operatorname{Spec}D$, the ring map
$h:D\to B$ corresponding to $e\circ\operatorname{Spec}(f)$ satisfies
$h=f\circ\varphi$, where $\varphi:D\to A$ corresponds to $e$. Similarly,
$f=h\circ\psi$, where $\psi:A\to D$ corresponds to $e^{-1}$. These two
factorizations give the two inclusions of ranges. The lemma `global_values`
writes $x$ as the image under `pointEquiv` of an algebra map $p$. It then
applies `spec_range` to $p$ and to the isomorphism formed by the coordinate
presentation `coordinateSchemeIso` followed by `isoSpec`, the canonical
isomorphism to the spectrum of global sections.

**Image formula.** The naturality of `pointEquiv` (`pointEquiv_comp`) shows
that extending coefficients along $f:A\to D$ composes the algebra map of the
point with $f$. The range of $f\circ p$ is $f$ applied to the range of $p$
(`values_map`).

**Lifting.** In `values_lift`, a point coming from $G(C)$ has its values in
the range of $f$ by the image formula. Conversely, suppose that all values of
$x=$ `pointEquiv` $p$ lie in the range of the injective map $f:C\to A$. Then
$p$ corestricts to the range subalgebra of $f$. Composing the corestriction
with the inverse of the isomorphism `AlgEquiv.ofInjective` from $C$ onto that
subalgebra gives an algebra map from the coordinate ring to $C$. By the
naturality of `pointEquiv`, the corresponding point of $G(C)$ maps to $x$.

**Change of base.** In `values_base`, $B$ is the range of its inclusion
$B\to A$. By `values_lift`, which is applied once for $G_S$ and once for $G$
(with $B$ regarded as an $R$-algebra), each containment is equivalent to
lifting the corresponding point to $B$-coefficients. The equivalence
`affineBaseChangeEquiv` between $G_S(B)$ and $G(B)$, and between $G_S(A)$ and
$G(A)$, is natural with respect to $B\to A$
(`affineBaseChangeEquiv_naturality`). So it identifies the lifts on the two
sides.
