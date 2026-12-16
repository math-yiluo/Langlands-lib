# Standard parabolics of a binary orthogonal group

`Langlands.Endoscopy.EvenOrthogonal.binaryParabolic` proves
[`BinaryParabolicStatement`](EvenOrthogonalParabolicStatement.md) for every
field $F$ of characteristic zero, $d\in F^\times$ and `StandardFlag 0 d`.
Write $G$ for the full isometry group of the binary form with pairing
$2(xx'-dyy')$ and $G^\circ$ for its determinant-one subgroup. The result
concerns groups of $F$-points.

The [flag and extension conventions](EvenOrthogonalParabolic.md) come from
Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations
and co-tempered A-packets of classical groups*, arXiv:2410.13504v3,
§§1.1–1.2, pp. 16–17 and §A.3, pp. 140–141 (`agikms-2410-13504-v3-pdf`,
SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).
The binary comparison follows from the algebraic definitions and needs
neither the local-field hypothesis of §1.1 nor a choice of root vectors.

## The two flags

With $m=0$ there are no hyperbolic pairs outside the binary plane. The
spanning families of `flag` and `oppositeFlag` are empty for every index,
so both spaces are zero. Every isometry preserves zero. Hence `borel 0 d`
is the top subgroup of $G^\circ$. Mapping it into $G$ gives
$B^\circ=G^\circ$, and imposing the opposite common flag gives
$T^\circ=G^\circ$ as well.

The only possible extra condition is a wing specified by $r\in F$ with
$r^2=d$. The last assertion of [`flagStatement`](EvenOrthogonalFlagProof.md)
says that every element of `borel` preserves `completion 0 r`, here the
line $F(r,1)$. It follows that all of $G^\circ$ preserves this line.
Since $(-r)^2=d$, the same assertion for $-r$ applies to the opposite
line $F(-r,1)$. Thus intersecting with the stabilizers of the selected
spaces gives $P^\circ=G^\circ$, and imposing the opposite spaces gives
$M^\circ=G^\circ$. This argument also covers a flag without a wing, the
only possibility when $d$ is nonsquare.

## Extension to the full group

The subgroup $G^\circ$ is normal as the kernel of the determinant. Thus
the simultaneous normalizer $T$ of $T^\circ$ and $B^\circ$ is $G$,
and $T$ normalizes $P^\circ$. This proves `s.Stable`. In this case
`StandardFlag.extend` takes the join with $T$ for both subgroups. Since
$T=G$, both joins give $G$, proving $P=M=G$.
