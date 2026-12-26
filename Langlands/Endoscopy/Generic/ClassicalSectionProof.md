# Constructing the local orbit sections

The theorem `classicalSection` proves `ClassicalSectionStatement`.

`classicalSection` uses a common lemma `skewSection`. Let \(\sigma\) be the
transpose or the conjugate transpose and \(b\) the Gram matrix. Expanding
\(\sigma(xz-zx)b+b(xz-zx)\) and using the two skew relations proves
closure under the commutator. Restricting its codomain to the Lie space
preserves the kernel. Rank-nullity therefore transports the matrix rank
calculations of `evenRegularRank` and `unitaryRegularRank`.

`isometrySection` gives a matrix unit \(u(y)\) tending to one at \(x\).
Set \(s(y)=u(y)\) when it belongs to the desired subgroup and use one
elsewhere. This still tends to one, hence takes the value one at \(x\)
and is continuous there. Conjugation preserves the vanishing power of
\(x\). Thus for nearby points on its orbit the isometry and intertwining
identities hold, giving \(yu(y)=u(y)x\).

For the even orthogonal group, the determinant of an isometry squares to
one by nondegeneracy of the Gram matrix. Near the identity the determinant
avoids \(-1\), so the isometry is special. In the unitary case the
isometry identity itself gives membership. Thus the chosen map agrees
with the intertwining isometry on the required part of the orbit.
