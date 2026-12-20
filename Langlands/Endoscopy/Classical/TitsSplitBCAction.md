# Pinned action on the split B and C Levi coordinates

`Langlands.Endoscopy.ClassicalTits.BC.ActionStatement` identifies the
conjugation on the actual standard Levis of symplectic and odd special
orthogonal groups over a p-adic field $F$. It is the coordinate form of the
transport by the based representative of AGIKMS §1.7, pp. 23–24, with the
splittings of A.3, pp. 140–142.

Let $c,d$ be two flags, $B$ a signed block map, and $a$ a signed permutation
of the axes corresponding to it as in `TitsBlocks`. The first clause asserts
existence of a `GenericIntertwining.Lift` with **both** the prescribed matrix
$N(a)$ of `TitsMatrix` and the action `BC.Acts`. Namely, via the two maps
`SplitBC.LeviBlocks.leviEquiv`, conjugation takes $(x,y)$ to
$(B\cdot x,y)$. Here the residual group is identified using equality of the
last cuts. On each target GL block, `BlockMap.act` reads the source block
in order and, for a nonzero sign, applies the pinned inverse transpose with
trivial field automorphism. The signed antidiagonal in that operation is
consistent with reversal and alternating column signs within a flipped block.

The second clause asserts that every `Tempered.SignedBlocks` on one flag
has a corresponding based relative $a$ and a lift with matrix $N(a)$
satisfying `Tempered.IsSplitBCLift`. Equality of the matrix specifies the
group element since the frame reads the defining representation.
