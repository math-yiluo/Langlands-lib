# Restriction of source tests to a semisimple slice

`Langlands.Endoscopy.Transfer.Descent.SliceRestrictionStatement` supplies
the source restriction in [semisimple descent](SemisimpleDescent.md) over a
nonarchimedean local field of characteristic zero. It applies also to a
twisted source. For every source test $f$ there is a family of tests $h_i$
on the connected centralizers such that

$$
 O^G_{s_i(x),\omega}(f)=O^{M_i}_{x,\omega_i}(h_i)
$$

for every branch and every indicated rational class on all sufficiently
nearby rows. Here $s_i(x)=j_i(x)\sigma_i$ is the slice map. Each $h_i$ is a
single Schwartz–Bruhat function independent of the row and representative.
The orbital integrals use the full rational stabilizers and carry no
discriminant factors.

## Geometric and measure hypotheses

`Chart.SourceGeometry` asks for the following data on each branch.

* `SliceCoordinates` identifies $M_i(F)$ topologically with a subgroup $H$
  of $G(F)$ through the specified slice embedding $j_i$. Conjugation on
  the slice agrees with the ambient twisted action through $j_i$, and
  $\omega_i=\omega\circ j_i$. An `OrbitMeasure` supplies a subgroup Haar
  measure and a compatible measure on $H\backslash G(F)$.
* `Chart.CompactTransport` requires that for each compact $L$ in $G(F)$
  there is a compact subset of $H\backslash G(F)$ containing every $Hg$
  for which $g^{-1}s_i(x)\alpha(g)\in L$, uniformly in the indicated $x$
  on sufficiently near rows. Individual properness of each regular orbit
  would only bound the conjugators one orbit at a time.
* `Chart.SliceMeasures` requires, eventually, the measure identifications
  of [OuterMeasures](../Weighted/OuterQuotient.md) for the two **neutral**
  stabilizers. In particular $j_i$ identifies their Haar measures and
  transports the Haar measure on $M_i(F)$ to the chosen one on $H$.
  The index of the neutral subgroup in the full rational stabilizer
  upstairs must be a fixed natural multiple $d_i$ of the corresponding
  lower index. The statement allows disconnected full stabilizers and
  uses the zero convention for a character that fails to descend.

This is an internal application of the finite outer sum in
[OuterQuotient](../Weighted/OuterQuotient.md) and the component formula
in [Orbital](Orbital.md). With $K$ small enough for the test and the
character, each outer coset $HgK$ contributes the pullback of $f$ by the
slice followed by conjugation by $g$, multiplied by $\omega(g)$ and the
quotient volume of $HgK$. Dividing the sum by $d_i$ accounts for the
change to full stabilizers. Existence of the charts and the uniform
compactness and measure hypotheses remain separate questions.
