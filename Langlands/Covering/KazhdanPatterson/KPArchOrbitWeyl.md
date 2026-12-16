# Complex Weyl normalization in upper entry coordinates

For $d=\operatorname{diag}(a_i)$ with nonzero complex entries,
`upperOrbital` integrates $F(u^{-1}du)$ over the upper unipotent group
using Lebesgue measure on the entries above the diagonal. For distinct
$a_i$ and continuous left unitary invariant $F$, `weyl_upperOrbital` proves
$$ |D(d)|\,\mathrm{upperOrbital}(F,a)=\mathcal A F((\log |a_i|)_i), $$
where $D$ is `weylDiscriminant` and the norm is the ordinary complex
modulus. This identity concerns integration over upper entries. Passing
to invariant measures on a centralizer quotient requires a separate
measure comparison.

The normalization follows from `weylDiscriminant_diagonalUnits`. Pair
opposite ordered roots in its product. For $i<j$, their combined absolute
value is
$$\left|1-\frac{a_i}{a_j}\right|\left|1-\frac{a_j}{a_i}\right|
=\frac{|a_i|^2}{|a_i||a_j|}\left|1-\frac{a_j}{a_i}\right|^2.$$
The product of the denominators $|a_i||a_j|$ is $|\prod_i a_i|^{k-1}$
by `prod_pairs_mul`. The first factors thus give `abelCharacter` and
the squared moduli give the orbit Jacobian. `abelTransform_logModuli`
from `KPArchOrbitCoordinates` finishes the proof.
