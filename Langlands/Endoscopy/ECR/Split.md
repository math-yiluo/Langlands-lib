# The two parts of an Arthur parameter

In `Langlands.Endoscopy.ECR`, `Catalog` supplies the local objects for a fixed
$E/F$. In the intended application $F$ is local of characteristic zero and
$E=F$ or a quadratic field extension. `U` models $E^\times$ with conjugation,
trivial for $E=F$. `G` indexes the quasi-split classical groups with full
orthogonal group in even dimension. The index can include the discriminant.
`Kind` records just the family. `Block` represents isomorphism classes of
irreducible $\phi\boxtimes S_d$, with $\phi$ on $L_E$ bounded on $W_E$.
The dimension is `lDim` times `arthurDim`. At finite places `lDim` includes
the Deligne factor. The last factor alone has dimension $d$.

The interpretation of `belongs` as membership in $\Psi(G)$, including
standard dimension, sign and determinant, is supplied. So are the test
`goodType` for a conjugate-self-dual block of the required type, conjugate
duality, twisting, determinant on direct sums, character regularity and the
conjugate-symplectic sign test. The interface does not construct the Weil
representations or verify these operations. `Parameter` requires membership
for the entire multiset `blocks` and checks the partition into good terms
and $B_{\rm bad}\oplus{}^c B_{\rm bad}^\vee$ relative to those inputs.

The finite type `P.I` indexes the good occurrences. `P.family` uses
`Packet.GoodFamily` with equality of block classes as its setoid.
`P.sArthur` writes the indicator `Packet.arthurElement` in basis form
$\sum_{d_i\text{ even}}e_i$. Each occurrence has its own coordinate,
including when two block classes coincide. For $s\in A_\psi$ the nonzero
coordinates determine `P.minus s`. `P.plus s` keeps the zero coordinates
and both halves of the bad part. Mapping the filtered finite sets as
multisets preserves repetitions. This partition is made before taking
any component quotient.

For each of these multisets $B$, `P.Factor B` requires a character
$\eta$ satisfying $\eta(\bar x)=\eta(x)^{-1}$ and a parameter for a chosen
group with all blocks equal as a multiset to $B\otimes\eta$. Its own
`admissible` field enforces the twisted membership. For symplectic $G$ and
odd $\dim B$, the character must equal $\det B$. For unitary $G$ and
$\dim B\not\equiv\dim\psi\pmod 2$, it must be conjugate-symplectic.
`P.Split s` retains both choices in positive, negative order.

## Source

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations
and co-tempered A-packets of classical groups*, arXiv:2410.13504v3,
`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`,
§§1.1–1.2 pp. 16–17, §1.5 pp. 20–21, §1.6 pp. 21–22 through Remark 1.6.1.
