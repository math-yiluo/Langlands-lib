# Realizing the longest-cell average in a spherical representation

`Longest.residueIwahori F m` is the inverse image of the upper triangular
subgroup of the residue general linear group in the integral group $K$ of
rank $m+1$. Write $I$ for this subgroup.

`Longest.exists_iwahori_vector` applies to a cover spherical model $M$ with
compact open lifted $K$, satisfying the spherical recursion and using a
uniformizer of order one. Suppose $x$ is fixed by the lifted $K$ and a linear
functional $f$ satisfies
$$
f(\pi(g)x)=M.\mathrm{sphericalVector}(z\cdot M.\mathrm{latticeModulus})(g)
$$
for a lattice character $z$ compatible with the scalar action and having
nondecreasing coordinate norms. Every subrepresentation containing $x$
contains an $I$-fixed vector $d$ for which $f(\pi(\kappa(k))d)=1_I(k)$ on $K$.

The argument realizes the calculation of `KPSectionLongestAverage` inside
the representation. `exists_average_vector` averages translates by a kernel
modulo a finite-index normal subgroup fixing the input. Conjugation permutes
the summands, so the result retains the input symmetries and its orbit
factors through reduction. For a Cartan translate we use the normal core of
the Cartan stabilizer as level. Conjugation by the Cartan representative
proves fixedness under that stabilizer, which contains all integral lower
triangular matrices. After translation by the reversal matrix this gives
$I$-invariance, since a lower triangular residue matrix lifts to a lower
triangular integral matrix.

Weight the resulting vectors by `Longest.coeff` and sum. At the identity the
coefficient is `Longest.average` at reversal, hence nonzero by the order on
the norms. For $k$ outside $I$, an upper-permutation-lower decomposition of
$k$ times the reversal modulo the maximal ideal must have a different
permutation. Indeed, reversal conjugates the lower triangular group to the
upper triangular group. The coefficient thus vanishes by `Longest.average_eq`.
Dividing by the value at the identity gives the assertion.
