# The pinned twist on signed representatives and refined GL subgroups

The theorem `twistedSubgroups` proves `TwistedSubgroupsStatement`.
The underlying calculation comes from Atobe, Gan,
Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and
co-tempered A-packets of classical groups*, `agikms-2410-13504-v3-pdf`,
SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`,
§3.3 pp. 67–69 and §3.4 pp. 69–70. On p. 68 the first flag refines the
outer flag, and the representative of $w_2$ carries the second Levi to the
first. On p. 70 the proof of Lemma 3.4.1(1) uses an equality of radical
intersections. The first assertion of (2) identifies the image of the
second Levi. The proof combines `orderedWeyl` and `twistedWeyl` with
the matrix calculations below. The quotient
topology and the operators on induced representations are separate questions.

## Signs on the Tits lift

Write $r(j)=n-1-j$, use zero-based coordinates and let $d_j(w)$ count the
inversions of $w$ starting at $j$. The only nonzero entry of column $j$ of
$t(w)$ is $(-1)^{d_j(w)}$ at row $w(j)$. Inverse transpose fixes both the
permutation factor and the diagonal sign factor of this lift. The field
automorphism fixes the signs.

To compute the antidiagonal contribution, put $S=\{k:k<j\}$ and
$T=\{k:w(k)<w(j)\}$. Then $|S|=j$ and $|T|=w(j)$. The set $T\setminus S$
counts the inversions starting at $j$, and reversal identifies $S\setminus T$
with the inversions of $rwr$ starting at $r(j)$. Subtracting the common
intersection from the two counts gives

$$
 d_{r(j)}(rwr)+w(j)=d_j(w)+j.
$$

Consequently $r(w(j))+r(j)+d_j(w)=d_{r(j)}(rwr)+2r(j)$. The two added
signs in `glTwist_entry` thus give exactly the sign on column $r(j)$ of
$t(rwr)$. The remaining entries vanish on both sides. This proves the
private lemma `glTwist_titsLift` for every coordinate permutation.

## Standard subgroups and Levi tuples

For a block shape $C$, reversing a coordinate of $C^{\mathrm{rev}}$ sends
its block $i$ to $i^{\mathrm{rev}}$ and its position $a$ to the reversed
position within that block. Indeed, the two starting offsets and the size
of the common block add to $n$ by `BlockShape.runOffset_reverse_add`.
In `glTwist_entry` the transposition and the two reversals carry a position
below the block diagonal to one below the original block diagonal. The
inverse is still in the original parabolic, so the entry vanishes. For the
radical the inverse also has identity diagonal blocks, and the two signs
at each diagonal position multiply to one.

The inverse of an embedded Levi tuple is the embedding of its componentwise
inverse. The off-block entries stay zero. In one reversed block of starting
offset $l$, the sign product at positions $a,b$ becomes
$(-1)^{l+a}(-1)^{l+b}=(-1)^a(-1)^b$. This proves `glTwist_leviEmbedding_field`
with exactly the smaller pinned twist in each reversed factor. In all three
subgroup comparisons, applying the inclusion to the reversed shape and
using involutivity gives equality. These calculations work over any field
with the indicated involutive algebra automorphism.

## Intersecting the radical with the outer Levi

`radical_map_inf_levi` handles a coordinate permutation $w$ that reorders
whole blocks both for a shape $B$ and for a shape $D$. Write $B',D'$ for
the transported shapes and $e=\operatorname{Ad}(t(w))$. Then

$$
 e(N_D)\cap M_{B'}=N_{D'}\cap M_{B'}.
$$

Write a test element as $e(g)$. By `weylConj_map_leviSubgroup`, membership
in $M_{B'}$ is equivalent to $g\in M_B$. For such a $g$ we need only test
pairs $i,j$ in the same $B$-block, since entries between different blocks
already vanish. The radical condition on these pairs is

$$
 j<i\quad\text{or}\quad D(i)=D(j)
 \qquad\Longrightarrow\qquad g_{ij}=\delta_{ij},
$$

where $D(i)$ denotes the block containing $i$. This follows from the
monotonicity of the block indices, the lower block zeros and the identity
diagonal blocks. Conversely the test gives all those zeros and identities.

Block reordering preserves and reflects equality of block indices for both
shapes. Within one $B$-block, $w$ preserves and reflects coordinate order
by `CuspidalSupport.isMinimalRepresentative_blockPermutation`. Finally
`titsLift_conj_entry` multiplies $g_{ij}$ by its row and column signs at
the new position $(w(i),w(j))$. These factors are nonzero and coincide
on the diagonal, where their product is one. The test at $(i,j)$ is thus
equivalent to the transported test at $(w(i),w(j))$. Surjectivity on
coordinates gives the test at every target pair. This proves the equality
in the ambient group without requiring $w$ to preserve order across outer
blocks.

## Application to the two orders

`flattenedParabolic_le` and `flattenedLeviEquiv_embedding` give the two
inclusions for the first flag. By the ordered Weyl calculation, $w_1$
preserves each outer block. The column formula therefore puts its lift
in $M$. The same calculation identifies the block reorderings of $w_1$
and $w_2$ with target shape `A.first`. Applying `weylConj_map_leviSubgroup`
gives the two conjugation identities.

Under `A.Matches σ`, the outer reordering takes the reversed outer shape
back to the original one. The twisted Weyl calculation supplies a reordering
of `A.first.reverse` to `A.first` with the very same coordinate permutation
$w$. The signed Levi comparison now applies to both shapes. The intersection
formula applied to the two reversed shapes, together with
`glTwist_map_unipotentSubgroup`, gives
$\operatorname{Ad}(t(w))\theta(N_1)\cap M=N_1\cap M$.
Finally the twisted Weyl calculation expresses $w'$ as a block reordering
from `A.second.reverse` to `A.second`. Applying the signed Levi comparison
once more gives $\operatorname{Ad}(t(w'))\theta(M_2)=M_2$ directly.
