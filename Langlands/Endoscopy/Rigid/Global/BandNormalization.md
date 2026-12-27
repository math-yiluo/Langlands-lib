# Restriction to the global band in the torus diagram

The right square in the first diagram of Kaletha, *Global rigid inner
forms and multiplicities of discrete automorphic representations*,
Theorem 3.7.3 (p. 47), uses the inverse of the isomorphism of §3.3,
Lemma 3.3.6 (pp. 29–30). The vertical arrow takes degree-zero families
in $X^*(Z)^\vee$ satisfying the archimedean conditions to homomorphisms
from the band to $Z$.

For a valid pair with quotient $q:S\to\bar S$, `TorusResidues` uses
$\bar Y/q_*Y$ for the dual character group. `torusResidues` applies the
reduction of `InfiniteResidues`, using torsion freeness of the geometric
cocharacter lattice. `TorusBandHom` uses locally constant equivariant
homomorphisms on geometric points with image in the point subgroup of $Z$.
The pointwise operations make this an abelian group, and `restrictionHom`
is restriction of a rigid cohomology class to the band.

`BandCorrespondsAt` gives the formula for a family $a$ and a band
homomorphism $\phi$ at one finite level of exponent $n$. The level contains
the support of $a$, and $\phi$ factors through its projection by a map
$\psi$. At each place choose a representative $y\in\bar Y$ of $a_v$ and
$\lambda\in Y$ with $q_*\lambda=ny$. The required identity is

$$
\psi(\delta_{v,1}(x))=\lambda(x)\qquad (x^n=1).
$$

Lemma 3.3.2(1) (p. 26) evaluates the dual character as $H(a,1,\dot v)$.
Under the coordinate change of Lemma 3.4.1 (p. 32) this is the identity
coordinate at $v$. The lattice class of
$y$ gives the map on roots of unity by evaluation of $ny$ in the source
lattice, as in Kaletha, *Rigid inner forms of real and p-adic groups*,
§4.1, (4.1). `LevelPoints.levelLocalization_delta` identifies this test
point with the image of the local identity coordinate.

On passing to exponent $mn$ the proof of `BandCorrespondsAt.mono`
composes $\psi$ with the transition and replaces $\lambda$ by $m\lambda$.
The new point maps to the old one evaluated at $x^m$. Thus the formula
in `IsTorusBandMap` holds eventually along any exhaustive tower.
`TorusFamily.Band` requires an additive equivalence with that formula for
each valid pair and equality of the two composites in the square. This
specifies the required compatibility and leaves existence separate.
