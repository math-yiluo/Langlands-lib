# Split central cocharacters and rational Levi transport for unitary groups

`Langlands.Endoscopy.ClassicalTits.Unitary.geometry` proves
`GeometryStatement` of `TitsUnitary` for every quadratic extension $E/F$
of p-adic fields and every flag of cuts. Write $r=2n$ or $2n+1$ for the
matrix size, $\bar i=r-1-i$ for reversal in zero-based indices and $\ell_c$
for `SplitBC.cutLabel b c`. By `QuasiSplitUnitary.mem_levi`, a unitary
matrix is in the Levi $M_c$ exactly when its entries vanish between distinct
labels.

## The split central lattice

The labels increase weakly and satisfy $\ell_c(\bar i)=-\ell_c(i)$.
Thus the level $-\ell_c$ is dominant for the positive coroots $e_i-e_j$
with $i<j$. Negative reversal fixes the level and permutes these coroots by
$(i,j)\mapsto(\bar j,\bar i)$. This proves standardness. Pairing a coroot
with the level gives zero exactly when the two labels coincide. Pairing
those same coroots with $x$ gives the second condition in `splitCenter_iff`,
which identifies the lattice with the integer vectors satisfying

$$
x_{\bar i}=-x_i,\qquad
\ell_c(i)=\ell_c(j)\ \Longrightarrow\ x_i=x_j.
$$

For $t\in F^\times$, let $g(t)$ be diagonal with entries $t^{x_i}$ in $E$.
The entrywise powers are multiplicative, so the diagonal matrix map lifts
to a homomorphism into $\mathrm{GL}_r(E)$. By `glTwist_entry`, the pinned
twist sends the $i$th diagonal entry to $t^{-x_{\bar i}}$. The two signs
cancel, conjugation fixes the base field, and inversion comes from evaluating
the homomorphism at $t^{-1}$. By `mem_groupOf_iff_fixed` the first condition
therefore puts $g(t)$ in the unitary group. It lies in $M_c$ and commutes
with each of its elements by the second condition, since left and right
multiplication scale every allowed entry by the same scalar. This includes
centrality at $-1$. Reading the underlying matrices is faithful, proving
`Frame.Realizes`.

## Pinned lifts and transport

A valid type A action has no flips. `matrix_eq_lift` identifies its prescribed
matrix with `NormalizedIntertwining.titsLift` of its permutation $w$. In
column $i$ the jump to row $w(i)$ has sign $(-1)^{d_i}$ with
$d_i=\#\{j>i:w(j)<w(i)\}$. By `TwistedGL.glTwist_titsLift`, twisting this
lift gives the lift of the reversal conjugate of $w$. Thus any permutation
commuting with reversal has a rational unitary lift (`lift_mem`).

For a relative action from $c$ to $d$, commutation with negative reversal on
the lattice implies commutation with reversal on indices. `relative_rev`
tests this identity on the vector with distinct entries $x_i=i$.
The permutation also maps the positive Levi coroots onto those of the
target. It preserves dot products, so the pullback of the target level is
orthogonal to the source Levi coroots and the transported source level is
orthogonal to the target Levi coroots. Block constancy in each direction
gives `relative_labels`, namely

$$
\ell_c(i)=\ell_c(j)\quad\Longleftrightarrow\quad
\ell_d(w(i))=\ell_d(w(j)).
$$

By `titsLift_conj_entry`, conjugation sends the entry at $(i,j)$ to
$(w(i),w(j))$ multiplied by the two signs. It preserves vanishing in both
directions, which proves transport of the actual Levis. The connected
subgroup in the unitary frame is the whole group, `outside` is false in
type A and neither Levi includes an extra component. Hence the same
calculation proves all the clauses of `Frame.Transport`.

## Exhaustion

Suppose a homomorphism represents $x$ as in `Frame.Represents`. Evaluate at
$2\in F^\times$. The powers $2^k$ for $k\in\mathbb Z$ are distinct in
$E$, by injectivity over $\mathbb Q$ and the characteristic-zero embedding.
The unitary equation for the diagonal matrix now implies $x_{\bar i}=-x_i$.
Every label-preserving permutation $w$ commuting with reversal has its
pinned lift in $M_c$. Compare the two orders of multiplication by $g(2)$
at $(w(i),i)$. Centrality and cancellation of the nonzero sign give
$2^{x_{w(i)}}=2^{x_i}$, hence $x_{w(i)}=x_i$.

In a nonzero label block, exchange two distinct indices and simultaneously
exchange their mirrors. These transpositions are disjoint because the
mirror label is opposite. Their product commutes with reversal and preserves
the labels. In the zero block, exchanging a single index with its mirror
already has both properties. This gives $x_i=x_{\bar i}=-x_i$ there, so
the whole zero block has exponent zero, including a possible fixed middle
index. This proves block constancy and hence `Frame.Exhausts`.

The matrix argument uses the unitary form and splitting of Atobe, Gan,
Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and
co-tempered A-packets of classical groups*, Appendix A.3, p. 142. It
supplies the unitary geometry for the representatives in §1.7, pp. 23–24
(`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).
