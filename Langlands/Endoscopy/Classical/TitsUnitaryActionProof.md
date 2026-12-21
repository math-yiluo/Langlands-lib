# The pinned action on unitary Levi factors

`Langlands.Endoscopy.ClassicalTits.Unitary.action` proves `ActionStatement`
of `TitsUnitaryAction`. For a quadratic extension $E/F$ of p-adic fields let
$\sigma$ denote its nonidentity automorphism. Write $r=2n$ or $2n+1$ for
the matrix size and $\bar i=r-1-i$ for reversal of zero-based indices.
The group uses the signed antidiagonal and the upper triangular Borel.

For every flag $c$ use `QuasiSplitUnitary.Levi.productEquiv` as the chart
$\phi_c$. Its map to the actual Levi $M_c$ inserts the general linear
blocks on the left, the smaller unitary matrix in the middle, and the
blocks forced by the unitary equation on the right. The entry formulas
`insertBlocks_left` and `insertBlocks_middle` prove `Reads`. The inverse
chart reads precisely these independent blocks. The same choice works for
all signed maps between all flags.

## Transport of the blocks

Suppose `Corresponds b B a` and put $w=\texttt{a.perm}$. The witness in
`BC.Corresponds` gives $c.\mathrm{last}=d.\mathrm{last}$. For each target
block $k$ of width $m$, let $q=B.\mathrm{perm}(k)$ denote its source block,
also of width $m$. Write $p_q(i)$ and $p'_k(i)$ for the corresponding
initial positions. The matching condition on the first $n$ axes and the
commutation of $w$ with reversal give `preimage_left` and `preimage_right`,
namely

$$
w^{-1}(p'_k(i)) =
\begin{cases}
p_q(i) & B.\mathrm{sign}(k)=0,\\
\overline{p_q(m-1-i)} & B.\mathrm{sign}(k)\ne 0.
\end{cases}
$$

Both formulas map onto a full block. Reversing gives the preimages of the
reflected blocks. On the residual paired axes the signed permutation is
the identity, and $w$ also fixes the unique reversal-fixed axis when $r$
is odd. Thus `preimage_middle` identifies the middle indices by the equality
of last cuts.

The fibers of each `cutLabel` are precisely these blocks. Applying the
bijections above on each fiber gives `labels`, which says that two target
indices have equal labels exactly when their preimages have equal source
labels. The lift $N=\texttt{titsLift}\ E\ w$ is unitary by `lift_mem`,
and `matrix_eq_lift` identifies its matrix with `matrix .linear E.Carrier a`.
By `titsLift_conj_entry`, conjugation moves the entry at $(i,j)$ to
$(w(i),w(j))$ and multiplies it by two signs. It therefore preserves the
required vanishing between distinct label fibers in both directions.
By `mem_levi` this proves `carries`, supplying the `GenericIntertwining.Lift`.

## Signs and the pinned twist

The sign on source column $i$ is $(-1)^{D_i}$ with
$D_i=\#\{k>i\mid w(k)<w(i)\}$. Suppose $w(s+u)=t+u$ for $0\le u<m$.
For any such $u$ one has

$$
s+u<k\ \text{ and }\ w(k)<t+u
\quad\Longleftrightarrow\quad
s+m\le k\ \text{ and }\ w(k)<t.
$$

Indeed, a later index inside the source interval maps later, and any
image inside the target interval has its preimage at the same offset.
The converse follows from the bounds on $u$. Thus `exponents` gives a
common sign on the interval, and the two signs on every diagonal block
entry cancel (`interval_entry`).

For an unflipped block this reads off $x_q$. For a flipped block the
absolute preimage $\overline{p_q(m-1-i)}$ equals $r-q+i$, where $q$ is
the endpoint of the source block. Hence it too describes a translated
interval. Now `insertBlocks_right` contributes the signs of the unitary
form. The two copies of $(-1)^{r-q}$ cancel, leaving

$$
(-1)^i(-1)^j\,\sigma\big((x_q^{-1})_{m-1-j,m-1-i}\big).
$$

By `glTwist_entry` this is the pinned conjugate inverse transpose.
`initial_entry` obtains exactly `BlockMap.act` after transporting across
the equality of widths. `middle_entry` applies the same interval argument
to the fixed middle block and gives the original $y$ under the equality
of last cuts. Injectivity of the inverse target chart now yields
$N\phi_c(x,y)N^{-1}=\phi_d(B\cdot x,y)$ as an equality of unitary points.

This is the forward group conjugation underlying the pullback of
representations by inverse conjugation in Atobe, Gan, Ichino, Kaletha,
Mínguez and Shin, *Local intertwining relations and co-tempered A-packets
of classical groups*, §1.7, pp. 23–24. The unitary splitting is that of
Appendix A.3, p. 142 (`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).
