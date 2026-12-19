# Trace powers on a represented lattice quotient

`Langlands.Ngo.Counting.degreeLattice` proves
[`DegreeLatticeStatement`](DegreeLattice.md) by applying
[`degreeScheme`](DegreeSchemeProof.md), the finite-type trace formula
in all degrees, to the quotient action. The action and the character
descend once. Only the Frobenius powers in the twisted groupoids and
in the trace vary with the degree.

## Projection of twisted points

Write \(f\) and \(p\) for the geometric point maps of the two represented
quotients \(q:G\to Q\) and \(\pi:X\to Y\). The compatible action of \(Q\)
on \(Y\) comes from [`latticeAction`](LatticeActionProof.md).
By [`latticeGroup`](LatticeGroupProof.md), \(f\) is onto and its kernel
is the image of the lattice on geometric points. By
[`latticeOrbit`](LatticeOrbitProof.md), \(p\) is onto and for any two
points in the same fibre there is a unique element of this image taking
the first to the second.

Both maps commute with geometric Frobenius by associativity of composition
on scheme points. In `compareTwists`, induction gives the same identities
for every power. With \(\sigma\) denoting geometric Frobenius on each
space, [`freeQuotient`](FreeQuotientProof.md) now gives an equivalence
\[
 E_n : \operatorname{DegreeTwists}(G,X,n)\simeq
       \operatorname{DegreeTwists}(Q,Y,n),\qquad
 (x,g)\longmapsto(p(x),f(g)).
\]
In particular, \(g\sigma^n x=x\) gives \(f(g)\sigma^n p(x)=p(x)\).
For \(n>0\) the finite-type formula gives finiteness on the right.
`IsFinite.of_equivalence` transfers it to the left before any choice of
character or coefficient comparison.

## Descent of the character

Let \(d\) be the component projection of \(Q\). The proof `descend` uses
the universal property of a surjective group homomorphism twice. First,
since \(\chi\) kills \(\ker f\), it factors as \(\psi\circ f\). Lifting
a point through \(f\) and using Frobenius equivariance proves that
\(\psi\) is invariant. By [`neutralPoint`](../../GroupScheme/FiniteFieldTorsorPoint/NeutralPointsProof.md),
each \(x\in\ker d\) has the form \(y(\sigma y)^{-1}\). Thus
\(\psi(x)=\psi(y)\psi(\sigma y)^{-1}=1\). The second factorization gives
\(\psi=\rho\circ d\).

Apply the inverse of the specified isomorphism
\(e_K:\overline{\mathbf Q}_\ell\simeq K\) on units to \(\rho\) to obtain
\(\xi\). Then \(\xi\circ d\) is invariant under Frobenius and
\(e_K(\xi(d(f(g))))=\chi(g)\) for all geometric \(g\).

## Comparison of the normalized masses

For \(n>0\), `fixedCard` chooses a degree \(n\) extension \(E/k\) and
an embedding into \(\bar k\). By [`degreeNeutral`](DegreeNeutralProof.md)
the two fixed kernels in `degreeMass` are in bijection with \(G^0(E)\)
and \(Q^0(E)\), respectively. The isomorphism \(G^0\simeq Q^0\) over
\(k\) from `latticeGroup` gives a bijection of these two point sets by
`Iso.homCongr`. Hence the normalizing orders agree.

For the weighted sum, the twist of \(E_n(x,g)\) is \(f(g)\). The
character comparison therefore identifies the weight upstairs with the
pullback under \(E_n\) of the quotient weight after applying \(e_K\).
The lemma `transport` uses [`presentation`](../../CategoryTheory/GroupoidPresentationProof.md)
to move the field map inside the weighted sum and
[`weightedCard_pullback`](../../CategoryTheory/GroupoidCardinality/Basic.md)
to transport that sum, including its automorphism denominators.
Together with preservation of multiplication and natural number casts this gives
\[
 \operatorname{degreeMass}_{G,X}(\chi,n)
 =e_K\bigl(\operatorname{degreeMass}_{Q,Y}(\xi\circ d,n)\bigr).
\]

The finite-type formula for \(\xi\) provides one family \(F_i\) of
restrictions of geometric Frobenius to the simultaneous translation
character spaces in compactly supported cohomology of \(Y_{\bar k}\).
Applying the mass comparison for each positive \(n\) makes the last
display equal to \(e_K(\sum_i(-1)^i\operatorname{Tr}(F_i^n))\).
