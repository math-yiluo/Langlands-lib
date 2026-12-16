# Congruence conditions for Hermitian triples

In the coordinates of `framePair`, let $I$ be an additive subgroup of the
coefficient algebra, stable under the involution $σ$ and closed under
multiplication. Let $a$ be symmetric and require that $x,ay\in I$ imply
$xy\in I$. These hypotheses form `IsFrameCongruenceLevel`.

The lattice $L$ of `frameCongruenceLattice` consists of the triples $(x,y,z)$
with $ax,y,z\in I$. This choice comes from testing the pairing against the
three standard vectors. `frameCongruenceSubgroup` consists of isometries $g$
such that $(g-1)e\in L$ for each standard vector $e$.

For the inverse condition the proof uses
$\langle e,(g^{-1}-1)f\rangle=σ\langle f,(g-1)e\rangle$.
The product hypotheses give $\langle L,L\rangle\subseteq I$. Thus for $x\in L$
the pairing of $gx$ with $e$ is in $I$, by expanding $g^{-1}e$ as $e$ plus
a lattice vector. This proves that $g$ preserves $L$ and gives closure under
composition.

* `frameCongruenceSubgroup_plane` compares the same linear map at two
  coefficients, one a unit. When the first standard vector is fixed, pairing
  with it proves the first coordinate is unchanged. All its displacements
  therefore have first coordinate zero and satisfy the same tests.
* `frameCongruenceSubgroup_null` assumes $a$ is a unit, $2c=1$ in the
  scalar ring and $c(xy)\in I$ whenever $x,ay\in I$. For a map fixing
  the middle standard vector, the conditions in `frameNullCoordinates`
  become $a(u-1),ap,s\in I$. Indeed `frameNull_data` gives the extra
  entry $-σ(p)au$ and the uncorrected entry $q=s-cσ(p)ap$. The first
  lies in $I$ by writing $u=1+(u-1)$, and the correction to $q$ lies in
  $I$ by the hypothesis on half products.
