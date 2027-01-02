# Ordered matching and orbital rays from a common rescaling law

`Langlands.Endoscopy.Tempered.packetNeighborhoods` proves
[`PacketNeighborhoodsStatement`](PacketNeighborhoodsStatement.md). The
rescaling hypothesis gives one new index for the source and both ordered
factors. The proof uses it at \(t^{-1}\) to compare classes in the charts
at scale \(t\), and at \(s^m\) to realize all three normalized rays.
Write \(R(t)\) for `dilationRadius t`, the Haar modulus of multiplication
by \(t\) on the field, viewed in \(\mathbb C\).

## Evaluation after rescaling

Suppose `A.Rescales B d t`. For a term at \(x\), the quotient measure
depends on the stabilizer of \(x\). The helper `onQuotient` takes the
subgroup, the measurable space on its left quotient and the measure as
a single argument. For the function \(u\mapsto f(u^{-1}\cdot x)\),
`term_apply` identifies the integral evaluated on chosen representatives
with the integral of the descended orbit function. This lets the proof
rewrite the whole triple using the equality in `Rescales`.

Reindex the sum for \(B\) by the given bijection. The actions commute,
so \(u^{-1}\cdot(t^2x)=t^2(u^{-1}\cdot x)\). Pulling the common weight
multiplier out of the sum gives the identity in `OrbitRow.Rescales.value`

\[
  B(f)=R(t)^d A\bigl(x\mapsto f(t^2x)\bigr).
\]

The test on the right is `scalarDilation ((t ^ 2)⁻¹) f` because
`scalarDilation` precomposes with the inverse scalar. At \(t=s^m\),
\(R(s^m)^d=(R(s)^d)^m\) and \((s^m)^2=(s^2)^m\). Extensionality on tests
therefore gives `OrbitRow.Rescales.ray`. Applying this identity to the
three rows at the single index supplied for \(q_0,s^m\) proves the ray
conclusion.

## Comparing the measured classes

`ChartRows.Fiber.corresponds` applies [`chartClasses`](ChartClassesProof.md)
at scale \(1\). The Lie representatives separate the orbits and cover
\(V\), and every conjugate of a representative belongs to \(V\). Hence
on the chart source, the union of these orbits is exactly the preimage
of the listed group classes. The common coefficient function on \(V\)
gives equality of weights at every meeting point. The two intersection
hypotheses, group separation, conjugacy chart and measure normalizations
then give a bijection with the group classes and equality of the quotient
measures after changing representatives.

Now let \(\sigma\) index a rescaling from \(A\) to \(B\) at \(t^{-1}\),
and let \(\tau\) match \(A\) with the group classes at scale \(1\).
`OrbitRow.Rescales.corresponds` matches \(B\) with the same classes by
\(\tau\circ\sigma^{-1}\). Transitivity of the quotient measure equalities
allows the same change of representative. The same element \(u\) moves
the points into the chart because

\[
  t^2\bigl(u^{-1}\cdot(t^{-2}x)\bigr)=u^{-1}\cdot x.
\]

The weights agree since \(R(t)^d R(t^{-1})^d=1\).

## Fixed neighborhoods for all scales

[`packetChart`](PacketChartProof.md) gives convergence for the two target
rows and identifies `chartMatches` on the connected tests with equality
of the ordinary source sum and the tensor of the target distributions
evaluated on the product test. The source identity subgroup is open,
hence locally compact. For each regular label \(\gamma\) with
\(\xi(\gamma)\in U\), take the common undilated fiber index and rescale
all three rows together by \(t^{-1}\). The comparisons just proved hold
at one index for \(\gamma,t\), as required by
[`chartTransfer`](ChartTransferProof.md). Continuity of the common
invariant at the identities allows that theorem to choose source and
factor neighborhoods independently of \(t\).

For each \(q\), [`tensorSlices`](../Generic/TensorSlicesProof.md) supplies
a product row \(M_q\) with distribution \(A_q\otimes B_q\).
[`tensorCharts`](../Generic/TensorChartsProof.md) uses these identities,
the componentwise action and the two chart targets containing the identity
to pass from the separate factor neighborhoods to `OrbitalNeighborhoods`.
The product exponent is \(r_1+r_2\). Thus for tests supported in the
resulting neighborhoods, the chart equations at any common scale imply
ordered matching.
