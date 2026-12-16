# Component groups of a stable split binary section

`Langlands.Endoscopy.Real.splitBinaryCentralizer` proves
[`SplitBinaryCentralizerStatement`](SplitBinaryCentralizerStatement.md).
For any group $\Gamma$, a stable section with trivial discriminant in rank one
has scalar standard image. Its special centralizer is the infinite torus
$\mathbf C^\times$, yet the special component group is trivial. The full
centralizer has component quotient given by the determinant sign.

This is the split binary calculation behind the passage to components in
Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations and
co-tempered A-packets of classical groups*, arXiv:2410.13504v3, Appendix E.1,
last paragraph on pp. 196–197 (`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).
The argument uses the usual topology on complex matrices. It needs no
hypothesis of discreteness of a Weil parameter and makes no assertion about
character transfer.

## From stability to the centralizers

Since the discriminant is trivial, the semidirect product multiplication
makes $L(\gamma)=\phi(\gamma).\mathrm{left}$ a homomorphism. Its value in
the full group is exactly `φ.toFull γ`, since the component factor is one.
Let $e:\mathbf C^\times\simeq SO_2(\mathbf C)$ be the isomorphism of
[`EvenOrthogonal.binary`](../Classical/EvenOrthogonalBinary.md) with
$d=r=1$. The character $\chi=e^{-1}\circ L$ satisfies $\chi^2=1$ by
`split_binary_stable`. This allows the trivial character. In split coordinates
the standard matrix is therefore

$$
\operatorname{diag}(\chi(\gamma),\chi(\gamma)^{-1})=\chi(\gamma)I.
$$

Scalar matrices commute with every matrix. Multiplicativity and injectivity
of `sourceMatrix` from [`EvenOrthogonal.sourceStatement`](../Classical/EvenOrthogonalSource.md)
then give commutation in the full group. The special centralizer is the
preimage of the full centralizer under inclusion, so it too is the whole
ambient group. The injection $n\mapsto e(n+1)$ from the natural numbers
proves infinitude.

## Comparing the determinant maps

For the family of two identical lines, `binary_bijective` says that
`evenProjection` is bijective. In additive notation,
[`Packet.evenComparison`](../Packet/EvenComparison.md) identifies `SOEven`
with the kernel of the same determinant. By injectivity any two elements of
this kernel agree, proving the subsingleton assertion.

By [`assemble_bijective`](../Classical/EvenOrthogonalComponentProof.md),
every full isometry has coordinates $(h,s)$ with $h$ special and
$s\in\mathbf Z^\times$. In these coordinates `parameterComponent` reads
$s$, which `det_assemble` identifies with the determinant after casting to
$\mathbf C$. Both signs occur in the centralizer by taking $(1,s)$.
`binaryProjection` composes this map with the inverse sign equivalence and
the inverse of `evenProjection`. Both preserve and reflect the identity.
This proves surjectivity and identifies the kernel with the special group.

## The identity component in split coordinates

Let $S$ be the split matrix image of the special group and $T$ that of the
full centralizer. The centralizer calculation gives $S\subseteq T$, and
$e(1)$ has matrix $I$. By `binary_connected`, $S$ is connected, so it lies
in the connected component of $I$ in $T$.

Conversely `sourceStatement` identifies the determinant of a split matrix
with the original determinant. By `det_eq_one_or_neg_one` it lies in the
finite discrete set $\{1,-1\}\subset\mathbf C$. The determinant is continuous,
so `IsPreconnected.constant_of_mapsTo` makes it constant on the component of
$I$, with value $1$. Thus every element represented in that component is
special. Combining the two directions with the kernel calculation gives the
second characterization of `binaryProjection` in the theorem.
