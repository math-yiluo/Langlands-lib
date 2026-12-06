# Haar volumes of ordinary centralizer Cayley boxes

`exists_measure_cayleyBox_base` gives the eventual absolute volume
formula in an ordinary centralizer tangent basis of size \(d\), under
commutativity of the unit-part commutant. For any Haar measure \(\mu\)
there is a finite positive scale \(s\) such that the level-\(m\) box
\(B_m\) is compact and \(\mu(B_m)=s p^{-md}\) for all sufficiently
large \(m\).

The \(p\)-adic sup norm identifies the coordinate box with
\(p^m\mathcal O^d\), where \(\mathcal O\) is the ring of integers of
the base completion. These boxes eventually lie within the
ultrametric Cayley chart of `KottwitzCayleyGroupLaw`. Dividing by \(p^m\)
and reducing each coordinate modulo \(p^k\) identifies the quotient by
the level-\((m+k)\) lattice with \(d\) copies of \(\mathbb Z/p^k\mathbb Z\).
The reduction uses the isomorphism between \(\mathcal O\) and
\(\mathbb Z_p\).

`KottwitzOrdinaryCayleyNeighborhood` gives compactness of the images
and puts each box in the neighbourhood filter of the identity. Thus
the Haar measure of a box in the chart is finite and positive.
The chart coset formula from `KottwitzCayleyBoxVolume` gives
\(\mu(B_m)=p^{kd}\mu(B_{m+k})\). At the initial level in the chart,
the proof takes \(s=\mu(B_m)p^{md}\) and uses the coset formula at all
subsequent levels.
