# The Levi of a standard even orthogonal flag with a wing

`Langlands.Endoscopy.EvenOrthogonal.wingLevi` proves
[`WingLeviStatement`](EvenOrthogonalParabolicStatement.md). Let $F$ be a
field of characteristic zero, $d\in F^\times$ and $r\in F$ with $r^2=d$.
Append $m+1$ to the common cuts and write the resulting endpoints as
$b_1<\cdots<b_t=m+1$, with $b_0=0$. For the wing through $(r,1)$ the
connected Levi in the field-point model is

$$
M^\circ \simeq \prod_{a=1}^t \mathrm{GL}_{b_a-b_{a-1}}(F).
$$

The equivalence in Lean goes from the product to $M^\circ$. Its action is
`Cuts.wingAction r` on every vector. If the last common cut $l$ (zero for
an empty set of cuts) is less than $m$, the same action identifies the
product with the whole Levi $M$. For $l=m$ the last factor has width one
and the theorem makes only the connected assertion. This includes $m=0$.

This calculation uses the extension rule and the split coordinates in
[EvenOrthogonalParabolic](EvenOrthogonalParabolic.md), derived there from
AGIKMS, *Local intertwining relations and co-tempered A-packets of classical
groups*, arXiv:2410.13504v3, §1.2 and §A.3. The proof below is linear algebra
in those coordinates. The component notation refers to the subgroups of
field points defined in that module.

## Paired axes and the flags

In the namespace `Wing`, `I c` indexes a position by its endpoint $b$ and
its offset in the interval $[s,b)$, where $s$ is the preceding cut or zero.
`pos_lt_iff` says that a position precedes an endpoint precisely when its
own block ends at or before that endpoint. This gives uniqueness of the
index. For existence, `pos_surj` takes the least endpoint strictly greater
than the position. The appended cut guarantees that it exists.

Use two copies of this index set, with vectors $u_i,v_i$ on the left and
right. At position $m$ these are $(1/2,1/(2r))$ and $(1/2,-1/(2r))$ in
the binary plane. They span the specified final lines because multiplying
by $2r$ and $-2r$ gives $(r,1)$ and $(-r,1)$ respectively. The Gram
pairing $B$ exchanges the two copies in the sense that
$B(u_i,v_j)=\delta_{ij}$ and the pairings within each copy vanish
(`dual`). Pairing a linear relation with each opposite axis proves linear
independence. Counting the positions gives a basis. `coord` identifies the
two coordinates of $x$ at $i$ with $B(x,v_i)$ and $B(x,u_i)$.

`spaces` expresses each flag as the spans of its initial segments at the
completed cuts. Hence an isometry preserves a flag precisely when every
column from that side has all its nonzero entries on the same side and in
blocks no later than the column's block (`upper_iff`). This follows from
the basis support criterion for a span, applied first to the smallest
selected space containing a given axis and conversely to all generators
of each selected space.

## Why the two actions are inverse transposes

Let $R(g)$ be the matrix `rep` in this basis and $i^*$ the index opposite
$i$. The adjoint calculation `rep_dual` gives

$$R(g)_{ij}=R(g^{-1})_{j^*i^*}.$$

For $g\in M^\circ$, a nonzero left entry requires the row block to be at
most the column block. Applying the right flag condition to $g^{-1}$ gives
the reverse inequality (`left_eq`). The two flags also rule out entries
between the two halves. Thus, if $A(g)$ is the block diagonal matrix of the
extracted left blocks, `rep_eq` gives

$$R(g)=\operatorname{diag}(A(g),A(g^{-1})^t).$$

Multiplying by $R(g^{-1})$ and using injectivity of block assembly proves
that the blocks extracted from the inverse are inverses block by block.

Conversely `act` takes any invertible left matrix $A$ to the isometry with
matrix $\operatorname{diag}(A,A^{-t})$. Its adjoint is its inverse, and
its determinant is $\det(A)\det(A^{-1})=1$. For the block diagonal $A$
assembled from a tuple, `act_mem` checks both flag conditions. Matrix
multiplication gives the homomorphism `embed`. Reading back the left
blocks proves injectivity, and the extraction above proves surjectivity
(`bijective`). Finally `pack_mulVec` restricts the sum for each row to its
own block. Substituting the paired coordinates gives exactly the defining
sum of `wingAction` (`embed_apply`).

## Why an essential wing gives the whole Levi

The reflection $\epsilon$ fixes all common axes on either side. It
normalizes the special group by the determinant formula, so it normalizes
both the standard Borel and the standard torus (`epsilon_pair`). Suppose
$l<m$. Positions $l$ and $m$ lie in the same last block. Take the
transposition on the left exchanging these positions, extended by the
dual action on the right. It belongs to $P^\circ$ by the column condition.
Its conjugate by $\epsilon$ sends $u_l$ to $v_m$, since the reflection fixes
$u_l$ and exchanges $u_m$ with $v_m$. This conjugate violates the left
flag condition. Thus the pair normalizer fails to normalize $P^\circ$
(`not_stable`). The definition `StandardFlag.extend` tests stability of
$P^\circ$ even when forming the Levi, so it gives $M=M^\circ$ here.
