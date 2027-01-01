# Matching of central lifts at a single cut

`mixedSourceDescent` proves [MixedSourceDescentStatement](MixedSourceDescent.md).
Write $O_x$ for `Orbit.value`, including its discriminant multiplier, and
$\Delta_R$ for the factor on the source of a row $R$. The equation
`R.Matches f t` is

$$
\sum_{y\in R.\mathrm{target}} O_y(t)
=\sum_{x\in R.\mathrm{source}} \Delta_R(x) O_x(f).
$$

For normalized constant terms, take any Levi row in `restrictions` and
choose its ambient row. Under the Levi bifactor hypothesis,
[`Row.Restricts.lifts`](../Classification/LocalPrincipalGeometricInductionProof.md)
identifies the lifted weights with those of this ambient row.
[`Row.Lifts.matches`](../Classification/LocalPrincipalDescentProof.md)
then gives matching of the two constant terms.

## Orbital integrals of a lift

The other direction uses the given expansions at the central translations.
The linear form [`Orbit.form`](../Classification/PrincipalRowForms.md)
integrates the orbital integrand with trivial character against the
specified quotient measure and multiplies by the discriminant.
Its value is $O_x$ by definition. If no conjugate of the
point of $x$ meets the nonzero set of a test, the integrand vanishes on
every quotient representative, so the value is zero (`value_miss`).

Consider one summand centered at $h$ with Levi level $V=P.\mathrm{level}(K)$.
Its normalized Levi coset is nonzero exactly on $Vh$. The ambient coset
has center $P.\mathrm{chart}.i(zh)$ and carries the inverse half modulus
at $zh$. Since $\varphi(h)\ne 0$, `OnRay` provides strictness there and
places $zVh$ in the chamber $C$ with constant half modulus.

* By `StrictOrbitStatement`, an ambient orbit meeting this summand contains
  the image of some $zm$ with $m\in Vh$. Thus an orbit missing the image
  of $C$ contributes zero to every summand (`Expansion.miss`).
* Suppose `InChamber` relates an ambient orbit $x$ to a Levi orbit $y$.
  If $y$ meets $Vh$, `ChamberStatement` supplies the measured class
  correspondence. Strictness then gives transport, and
  [`Descent.Transports.value_eq`](../Classification/LocalPrincipalTransportValue.md)
  identifies the normalized values. If $y$ misses $Vh$, an ambient meeting
  would give a point $m$ as above. The chamber conjugacy equivalence would
  put $m$ in the orbit of $y$, a contradiction. Both values then vanish.
  Summing with the common coefficients gives $O_x(f)=O_y(\varphi)$
  (`Expansion.incident`).

## The incident label and its scalar

Fix an ambient row $R$. If its `Incidence` witness is `none`, the source
orbits miss the source chamber and the target orbits miss all target
chambers. Both sums vanish. For `some i`, only $t_i$ can contribute on
the target. Using repleteness, deformation and the bifactor and central
family hypotheses, [`Deforms.row`](../Classification/LocalPrincipalIncidenceCover.md)
gives an enlarged Levi row $U$ and bijections $e,e'$ from its source and
target to those of $R$. They pair orbits in the respective chambers and
satisfy $\Delta_R(e x)=\chi_i\Delta_U(x)$.

To prove matching on $U$, `enlarged` uses `Row.enlarge` at the two Levi
levels of the expansions. This gives central shifts into a row of
`restrictions`. Each test is left invariant by its level because every
normalized coset is (`Expansion.fixed`). Thus
[`Orbit.Shift.value_eq`](../Classification/LocalPrincipalShiftsProof.md)
preserves the orbital values. The shifts also preserve the source factors,
so reindexing brings matching back to $U$.

Finally, reindex the ambient sums by $e,e'$ and apply `Expansion.incident`
on both sides. The desired equation becomes

$$
\chi_i\sum_{y\in U.\mathrm{target}} O_y(\psi_i)
= \sum_{x\in U.\mathrm{source}} \chi_i\Delta_U(x) O_x(\varphi).
$$

This is matching on $U$ multiplied by $\chi_i$. The argument also covers
an empty source sum.
