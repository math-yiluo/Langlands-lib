# The two compact binary packet sums as a single circle integral

`Langlands.Endoscopy.Real.compactBinaryPacket` proves
[`CompactBinaryPacketStatement`](CompactBinaryPacketStatement.md). Let
$G=\mathrm{SO}(2(x^2-dy^2))(\mathbb R)$ with $d<0$, let $\theta$ act by the
distinguished reflection, and write $e:S^1\simeq G$ for the rotation chart.
For every continuous complex test $f$, circle Haar measure $\mu$ and $t\in G$,
the unique value of each outer sum is

$$
 I_t=\int_{S^1} f\big(e(z)t\theta(e(z))^{-1}\big)\,d\mu(z).
$$

## From a stable section to a finite group

With $r=\sqrt{-d}$, `Real.sq_sqrt` gives $r^2=-d$. The proof takes the chart
from [`compactBinaryChart`](CompactBinaryChartProof.md) in the coordinate
$x+iry$. For either complex square root defining the Weil discriminant $\chi$,
`nonsplit_sign` gives $\chi(j)=-1$. For a stable section $\phi$,
`stable_iff_matches_one` then gives the norm equation for the trivial character
in every choice of dual coordinates. By `Matches.unique` every matching
character equals this one, since the norm is onto the circle.

The two lines $1,\chi$ are distinct. Write $C$ for their full component group
modulo diagonal signs. The determinant $q:C\simeq\mathbb Z/2$ is
`CompactBinary.determinant`. Applying `CompactBinaryCentralizerStatement.quotient`
and `parameter_finite` to
[`compactBinaryCentralizer`](CompactBinaryCentralizerProof.md) shows that the
full parameter centralizer is finite and its projection onto $C$ is surjective.
This allows the proof to use `CompactBinary.IsRotation.comparison` twice, at
universe zero for this projection and at arbitrary universe for every finite
refinement $p:D\twoheadrightarrow C$.

## Evaluating the singleton

Fix such a $p$ and take $s\in D$ with $q(p(s))$ the nonidentity element.
Its inverse is the same element. The trivial character $\xi$ on $G$ is invariant
and satisfies $\xi^2=1$. Thus [`rankOneFibre`](RankOneFibreProof.md) gives
the required `IsCorrespondence` for the fibre of extensions and the weighted
trace formula for each label. The empty root set gives `correction_eq_one`.

Let $\nu$ be the pushforward of $\mu$ along `liftChart e` to the whole subgroup
of $G$. The lemma `IsRotation.trace_integral` gives integrability and the
identity

$$
 1\cdot\int_G f(g)\xi(g)\,d\nu(g) = I_t.
$$

Indeed, for $t=e(b)$ the orbit map in circle coordinates is $z\mapsto bz^2$.
Translation and the surjective squaring homomorphism both preserve $\mu$.
The two square roots therefore contribute no extra factor.

The proof exhibits `HasRefinedCosetSum` at $I_t$ by taking all occurrences.
There is just one, and the identity isometry of the trivial line witnesses its
stability. Choosing the trivial component extension in the weighted trace
formula gives exactly the integral above. Summing over `Unit` leaves $I_t$.

## Uniqueness and arbitrary extensions

Either one-dimensional block supplies the odd dimension required by
[`evenOuterPacket`](EvenOuterPacketProof.md). Under its identification of the
connected component group with $\ker q$, the transported packet pairing is
still trivial. Thus the correspondence already obtained applies. The character
line is irreducible and unitary, the reflection action is continuous, and
`characterLine_trace` gives the ordinary trace from the same integrability
statement. The theorem gives uniqueness of the refined sum and its equivalence
to `HasEvenExtensionSum` at every proposed value. The explicit singleton
calculation therefore characterizes both sums by equality with $I_t$.

The arbitrary extension and its weight follow Atobe–Gan–Ichino–Kaletha–Mínguez–Shin,
Appendix E.1, pp. 195–197, especially (ECR), items (5)–(6) on p. 196
(`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).
The sign convention and the dual character at the inverse follow Kaletha–Mezo,
§4.6, p. 27 and (6.1.1), p. 38 (`kaletha-mezo-2605-06922-v1-pdf`, SHA-256
`30ef61d5cb8797556d41b801b90eb2ce0f7bc05b1f7c6ea03c39b378290b2a2e`).
The circle integral is an internal binary calculation. It uses the given Haar
measure directly and includes neither a transfer factor nor division by a
stabilizer volume.
