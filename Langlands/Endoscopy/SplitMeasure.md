# Measure preservation in the split quotient chart

`Langlands.Endoscopy.splitTwist.splitMeasure` proves `SplitMeasureStatement`.
It adapts the compact test argument of `splitQuotientChart_symm_measurePreserving`
in `Langlands.BaseChange.SplitMatchingQuotient` to the exchange of two groups
in `Langlands.Endoscopy.SplitOrbital`.

Let $G,H$ be second countable locally compact Hausdorff groups, with Haar
measures $\mu,\eta$ matched by the topological group isomorphism
$\tau:H\to G$. For $\delta=(d,b)$ write $C$ for its twisted centralizer and
$Z$ for the centralizer of $d\tau(b)$. First projection $e:C\to Z$ is a
topological group isomorphism. Assume it carries $\mu_C$ to $\mu_Z$, where
both are right invariant Haar measures. Use the Borel measurable spaces
and the compatible quotient measures $\nu_C,\nu_Z$ for the pairs
$(\mu\times\eta,\mu_C)$ and $(\mu,\mu_Z)$, respectively.

The ambient chart $T(x,y)=(x,x^{-1}d\tau(y))$ induces the quotient chart
$\Theta$ taking $C(x,y)$ to $(Zx,x^{-1}d\tau(y))$. We prove
$$
(\Theta^{-1})_*(\nu_Z\times\mu)=\nu_C.
$$
Both centralizers are closed by continuity of the defining conjugation maps.
Thus the quotient spaces are locally compact and Hausdorff. The open quotient
projection gives second countability of $Z\backslash G$. Compatibility gives
regularity of both quotient measures, and the locally finite product on
$(Z\backslash G)\times G$ is regular by second countability and local
compactness. Its image under the homeomorphism $\Theta^{-1}$ is regular too.
It therefore suffices to compare integrals of real continuous compactly
supported functions $\varphi$ on $C\backslash(G\times H)$.

By `exists_positiveLifting_of_isMulRightInvariant` choose a real continuous
compactly supported $f$ on $G\times H$ with
$\varphi(Cp)=\int_C f(cp)\,d\mu_C(c)$. For $p=T^{-1}(y,a)$,
`ambientChart_mul` gives $T(cp)=(e(c)y,a)$. Changing variables by $e$ yields
$$
\varphi(\Theta^{-1}(Zy,a))=\int_Z f(T^{-1}(zy,a))\,d\mu_Z(z).
$$
For fixed $a$, the slice $y\mapsto f(T^{-1}(y,a))$ has compact support
because $y\mapsto(y,a)$ is a closed embedding. Integrating the displayed
identity over $Z\backslash G$ and applying the real Weil formula for
$\nu_Z$ gives $\int_G f(T^{-1}(y,a))\,d\mu(y)$.

Integrate next over $a$ with respect to $\mu$. Fubini applies on both
products since $\varphi\circ\Theta^{-1}$ and $f\circ T^{-1}$ are continuous
with compact support. By `measurePreserving_ambientChart`, the resulting
integral of $f\circ T^{-1}$ against $\mu\times\mu$ equals the integral of
$f$ against $\mu\times\eta$. The Weil formula for $\nu_C$ identifies this
last integral with $\int\varphi\,d\nu_C$, proving the claimed equality.
