# Signature and the cohomology kernel for real rotations

Fix a marked complex chart $E$ above a real chart of signs $z$ on $m+1$ planes. Let $R$ have [strongly regular coordinates](ProductRealStrongRotation.md) in this chart, $G$ be the complex special orthogonal group with the given real structure and $T$ the centralizer of $R$. Write $p(r)$ for the number of positive planes of a sign tuple $r$. With $D$ the [ordinary conjugacy datum](ProductRealRotationDatum.md), `kernelEquiv` computes the fibre over the neutral class as a pointed set

$$
\{r:p(r)=p(z)\}\ \xrightarrow{\ \sim\ }
\ker\big(H^1(\mathbb R,T)\to H^1(\mathbb R,G)\big),\qquad r\longmapsto [r/z].
$$

The map uses `cohomology` to interpret sign classes in $T$. Here $H^1$ uses the group of order two acting on complex points. The fibre need not be treated as a subgroup.

## Triviality in the ambient group

[Reconstruction](../TwistedConjugacyReconstruction.md) tests triviality by a boundary $x\tau(x)^{-1}$ in $G$ for every Galois element $\tau$. The identity equation is automatic. At conjugation `boundary_iff` converts the equation into the chart cocycle condition for $x^{-1}$. This gives `includeH1_classOf_iff` for any torus cocycle.

For $r/z$, [chart descent](ProductRealChartDescent.md) produces a real chart of signs $r$ if this equation holds. The real signature theorem then forces $p(r)=p(z)$. Conversely, [existence of a marking](ProductRealOrbitLabels.md) gives a chart of signs $r$ with the required orientation. Its transition has determinant one and cocycle $r/z$, so its inverse supplies $x$. This proves `includeH1_sign_iff`. The [ordinary sign classification](RealEllipticOrdinary.md) and bijectivity of division by $z$ now give the equivalence. The assignment $z$ maps to the neutral element.

## Rational classes

`rationalSigns` composes the [general parametrization](../TwistedConjugacy/Parametrization.md) of the rational classes in the geometric orbit with the inverse of `kernelEquiv`. Its value on a transporter class maps back to that transporter's invariant. The identity transporter gives $z$. Counting assignments gives $\binom{m+1}{p(z)}$ both for the fibre and for the rational classes.
