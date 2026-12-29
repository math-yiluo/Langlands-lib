# The two projections of a dihedral class at a real place

`DihedralReflectionStatement` tests the split type (a) comparison on two
products related by real reflection. Its starting identity is Arthur,
*The Endoscopic Classification of Representations*, §3.3, p. 143,
(3.3.9)–(3.3.10), with the identity quotient after subtracting the
quasisplit stable term. The comparison weights come from Labesse and
Langlands, *L-indistinguishability for SL(2)*, pp. 762, 766 and 773–775,
Proposition 6.7, with determinant subgroup $\{1\}$ and index one. The
projection criterion is a deduction using the geometric results of
`Langlands.Endoscopy.EllipticSL2.RealStability`.

## Inputs at the real place

Fix a `Dihedral.Pair` over the class $c$ and a `PacketTest` on the
product $f$. Assume admissibility, the class identity, stability of the
split and indicated torus class expansions, and the `SoleFibre` condition
at a level containing the exceptional places. These are the inputs for
the class calculation in `DihedralComparison`.

At one real place fix an identification of the local group with
$\mathrm{SL}_2(\mathbb R)$. In `RealFactor`, $J$ expresses the local
tests in these coordinates as smooth compactly supported functions. Keep
all other factors fixed. Assume that equality with the original test on
regular stable orbital integrals there gives equality of global stable
orbital evaluations. Assume also that the torus orbital map on these
products factors linearly through `realTransfer` for $d$ nonsquare over
$\mathbb R$, with Haar measures $\mu,dt$, additive character
$x\mapsto\exp(2\pi i a x)$ and pinning parameter $t$. The same linear
map works for every replacement at this place.

Take a local test $q$ such that $Jq$ is the pullback of the original
local function by conjugation by $\operatorname{diag}(-1,1)$. The
statement requires such a test as input. It constructs the product $u$
with this one substitution, using `replaceAt` to keep the original list
of actions and signs. It supplies matches $g,g'$ for $f,u$ at all data.

## The check

Write $x,x'$ for the invariant values at $c$ on $f,u$. The full split
stable class vectors coincide, and the full class vectors on the
specified torus at $g,g'$ are negatives. If $y$ is the stable value at
$c$ on $f$ and $s$ the sum of the two inverse-character class values
on $g$, the coefficient is $1/4$ and
$$
y=\frac{x+x'}2,\qquad s=2(x-x').
$$

For the additional comparison, `ExchangesSigns` requires a permutation
of the labels at this place reversing signs, with the operator at $q$
conjugate by a continuous linear equivalence to the original operator at
the permuted label. For the unsigned, signed and multiplicity-weighted
sums $U,D,M$ of `DihedralClass`, use primes for the replacement product.
The conclusion gives $U'=U$, $D'=-D$ and
$$
 (x=M\ \land\ x'=M')
 \quad\Longleftrightarrow\quad
 (y=U/2\ \land\ s=2D).
$$
This compares both proposed evaluations simultaneously. It assumes no
value of either class distribution and no endoscopic character identity.
It leaves open the construction of the class fibre, the local realization
of the orbital maps and the verification of `ExchangesSigns` for a
particular list of constituents.
