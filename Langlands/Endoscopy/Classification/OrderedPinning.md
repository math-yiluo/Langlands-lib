# Restriction through common pinning coordinates

`PacketTable.Orbital.Datum.OrderedPinningStatement` compares the reduced
factors of two [ordered data](OrderedCoefficients.md) over a characteristic
zero nonarchimedean local field. The relation $R$ is fixed on their full
matching loci. Use `Datum.Along` of [OrderedCalibration](OrderedCalibration.md)
for the comparison with the two Levi inclusions. All the coordinates below
refer to the actual `A.relative` bifactors of the two data.

This criterion is derived from Mœglin and Waldspurger, *Stabilisation de
la formule des traces tordue*, vol. 1, I.2.1–2, pp. 28–33, and the
restriction in I.3.3, p. 60. In particular the geometric representative
on p. 29 and the Weil representative on pp. 31–32 both involve the two
matching pairs. The inverse pairing on p. 32 is the convention of
[Bifactor](../SimultaneousTransfer/Bifactor.md).

## Inputs

`Graph` retains both matching pairs $x,y$ and the proof of $R(x,y)$.
`Pinned` supplies two pieces of information.

* At each graph point `Roots` uses a [root line](LocalPrincipalFactorLine.md)
  with a rational weight and trivial asymmetric characters. Its orbits
  display the ambient terms at scalar one. The zero-weight orbits index
  the Levi terms. For each retained orbit `SameRoot` identifies the two
  fields in splitting coordinates. The types and dual norms are the
  prescribed ones. Norms and $a$-data embed as the same elements, and
  both characters evaluate the same $\chi$-datum there. The weight is
  intended to come from a split cocharacter cutting out the Levi.
* For **every two** graph points `Span` uses a common pair of complexes
  with pairing and cycles, with a projection to each of the two given
  relative terms. On the geometric side the cochain maps go out of the
  common complex. On the Weil side they go into the common complex. Each
  pair of maps must be adjoint on all cycles. This is an input about the
  pairings, independent of any chosen pair of representatives. For a
  geometric evaluation model see the naturality square of
  [GeometricComplexEvaluation](../Weighted/GeometricComplexEvaluation.md).

Here is the precise pinning condition for each such projection, in the
style of [PinnedNormalizers](../Weighted/PinnedNormalizers.md). For a map
of complexes $f:C\to C'$ in either direction above use based coordinates
$j$ in a group with action of $\Gamma$, the Galois or Weil group as
appropriate. Write $n_\sigma,m_\sigma$ for the two normalizer words
and $g$ for the transporter of the splittings. `Words` requires
$$
j(\sigma_C v)=n_\sigma\sigma(j(v))n_\sigma^{-1},\qquad
j(x_\sigma)=n_\sigma\sigma(g)m_\sigma^{-1}g^{-1}.
$$
The coordinates $j$ are injective. `Comparison` uses an equivariant
homomorphism $\phi$ between the based groups, inducing $f_0$ on these
tori. It carries the first words to the first words, and the second to
the second. The new transporter must be $j'(u)\phi(g)$ for a torus point
$u$. The second coordinate of the incoming cycle must be the image of
the old second coordinate under $f_1$, times $d'u$.

These conditions allow a comparison in simultaneous pinnings where
the lifts, including the root products in them, are compatible after
passing to the indicated groups. There is no need to assert that an
inclusion of derived covers induces a map between the two quotients by
anti-diagonal centers. Centrality in a Levi need not give centrality in
the ambient group. Existence of a common lift with these properties is
an explicit realization hypothesis. Neither the choice of the pinnings
and lifts nor their compatibility follows from the numerical atlas.

## Result

Use the absolute ratio `calibration` at a single graph point, or one
on the empty graph. `Agreement` gives a common bifactor on the graph
with [root and pairing restrictions](../SimultaneousTransfer/LeviBifactor.md)
to both sides. Its factor is the aligned reduced Levi factor pulled back
to the graph. This equals the ambient reduced value at every graph point.
This compares all lifts simultaneously and also covers different rows,
without any initial equality between the two absolute normalizations.
