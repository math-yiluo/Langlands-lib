# Unit comparisons over the factor fields of the torsion power

`KPIntegralFactorComparisons` isolates the weighted integral and coefficient
calculations in the noncoprime part of the integral unit comparison. It is
derived from `KPIntegralNoncoprimeCentralizerIdentity` by the Jordan
factorization of the covered integrand and the product coordinates of
`KPIntegralTorsionCentralizerCharacter`.

Take an integral $g=su$ in a topological Jordan decomposition with $g^n$
regular semisimple and $\gcd(n,\operatorname{ord}(s))>1$. Write $M=Z(s^n)$.
The comparison takes every system of coordinates as in the definition. In
particular $s^n$ acts by scalars $x_i$ generating the product of the fields
$L_i$, the vector space coordinates identify the integral lattices, and
$f$ identifies $M$ with the product of the corresponding general linear
groups, compatibly with the actions and integral subgroups.

The statement asks for complex numbers $a_i,b_i,z$ with

$$
z\prod_i a_i=D(g^n)\,ε(\operatorname{kpTwistedStarCoefficient}(g))^{-1},
\qquad z\prod_i b_i=D(g),
$$

where $D$ denotes `kpWeylDiscriminantFactor`. Each factor must satisfy
`RelativeUnitComparison` with ordinary element $f(g)_i$, weighted element
$f(u)_i$, coefficients $a_i,b_i$, and its integral subgroup as test subgroup.
The weight is the inverse of $ε$ applied to `kpIntegralHilbertWeight` at the
determinant, with first entry $x_i$ and exponent $k$. The common scalar $z$
allows a normalization shared by the two products.

## Assembly theorem

`kpIntegralNoncoprimeCentralizerIdentity_of_factorComparisons` assumes this
statement in characteristic zero, with $n$ prime to the residue characteristic,
a primitive $n$th root in the base, the indicated diagonal Hilbert pairing law
for the twisted cocycle, and a splitting over the integral group. It proves
`KPIntegralNoncoprimeCentralizerIdentity`.

The Jordan parts are integral by closedness. The order relation supplied by
the decomposition has exponent of valuation one, so
`kpIntegralTorsionCentralizerCharacter` gives the required coordinates and
expresses the commutator as a product. Elements supported in single factors
identify their centralizers of $f(g)_i$ with subgroups of the centralizer of
$g^n$. Regularity makes them commutative, hence their Haar measures are
right invariant. The general linear groups have two-sided Haar measures as
well. The proof applies `RelativeUnitComparison.pi`, pulls back along $f$
by `RelativeUnitComparison.of_equiv`, and multiplies both sides by $z$.
`kpIntegralCentralizerIdentity_of_relativeUnitComparison` then gives the
covered comparison. The factor identities and coefficient equalities remain
hypotheses of the theorem.
