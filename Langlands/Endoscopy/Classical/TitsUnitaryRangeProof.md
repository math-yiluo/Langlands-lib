# Signed blocks for the absolute unitary Weyl action

`Langlands.Endoscopy.ClassicalTits.Unitary.rangeStatement` proves
[`Unitary.RangeStatement`](TitsUnitaryRange.md) for any two flags of cuts
$c,d$ and for both sizes $N=2n$ and $N=2n+1$. The key step is
`Paired.relative_iff`. It compares the positive Levi coroot condition in
absolute type A with the one in type C for even size and type B for odd
size. Both conditions test the same ordering of coordinates within blocks.

## Passing between permutations

Number the coordinates from zero and write $\bar i=N-1-i$. An absolute
type A action has all flips false, so it acts by a permutation $P$. For
a relative action, commutation with negative reversal on the lattice gives
$P(\bar i)=\overline{P(i)}$ by `relative_rev` of
[TitsUnitaryProof](TitsUnitaryProof.md). Thus $P$ permutes the two-element
orbits of reversal. In odd size it fixes $n$, the unique one-element orbit.

For $i<n$, write the image of the initial member of each pair as

$$
P(i)=\begin{cases}
 p(i) & \text{if the flip at }i\text{ is false},\\
 \overline{p(i)} & \text{if the flip at }i\text{ is true},
\end{cases}
\qquad p(i)<n.
$$

The permutation $p$ and the flips give a signed permutation $u$.
`Paired.of_relative` obtains it from `BC.Transporter.signed_of_rev` of
[TitsBCClassificationProof](TitsBCClassificationProof.md). Conversely,
`Paired.exists_absolute` uses `BC.Transporter.perm` to extend $u$ to $P$
with the required reversal symmetry. The two coordinate sets have the same
size, and `BC.Transporter.idx` identifies them by their numerical indices.
`Paired.row_eq` proves that the initial formula determines the entire row
permutation by reversal and the middle fixed point. Hence $u$ determines
$P$ (`absolute_unique`), and the row permutation recovers $u$ by
`BC.Transporter.signed_injective` (`signed_unique`).

## The relative condition

Let $\ell_c$ denote `SplitBC.cutLabel b c`. On the full ordered set of
coordinates this is also the label `BC.Transporter.lab b c` by `lab_eq`.
The type A level is $-\ell_c$, so `Paired.diff_mem` gives

$$
e_i-e_j\in\mathrm{pos}_c
\quad\Longleftrightarrow\quad
\ell_c(i)=\ell_c(j)\ \text{ and }\ i<j.
$$

Indeed the pairing with the level vanishes exactly for equal labels.
Positivity forces $i<j$ by pairing with $(N,N-1,\ldots,1)$, and every
such ordered difference is positive. These differences exhaust the
positive Levi coroots. Under the paired action their images are
$e_{P(i)}-e_{P(j)}$.

Suppose first that the absolute action is relative. The displayed test on
images shows that $P$ is increasing on each source label fiber. Moreover,
`Unitary.relative_labels` gives
$\ell_c(i)=\ell_c(j)\iff\ell_d(P(i))=\ell_d(P(j))$. By `Paired.row_eq`
these are precisely the hypotheses of `BC.Transporter.relative_of_order`,
which proves that $u$ is relative.

Conversely, for relative $u$, `BC.Transporter.relative_labels` and
`relative_order` carry each equal-label ordered pair to another such pair.
They apply also to $u^{-1}$ by `relative_inverse`. The two row permutations
are inverse, so the forward test gives inclusion of the positive Levi
systems and the inverse test gives surjectivity. Finally $P$ commutes with
reversal and acts without signs, so its lattice action commutes with
negative reversal. This completes the reverse implication.

## The block correspondence

Apply [`BC.rangeStatement`](TitsBlocksProof.md) to $u$. It gives a unique
width-preserving signed block map $B$ reading source blocks from target
blocks. The sign reverses the offset within a flipped block, and the
residual indices are fixed. Uniqueness of $u$ for $P$ therefore gives
uniqueness of $B$ for $P$. In the other direction $B$ gives a unique $u$,
which extends uniquely to the absolute action. Every corresponding $u$ is
relative by the same block theorem, hence so is the absolute action by
`Paired.relative_iff`.

The Borel-pair condition and the unitary splitting come from Atobe, Gan,
Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and
co-tempered A-packets of classical groups*, §1.7, pp. 23–24 and Appendix
A.3, p. 142 (`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).
The comparison uses only permutations and coroot tests. It imposes no
symplectic or orthogonal matrix condition on a unitary element.
