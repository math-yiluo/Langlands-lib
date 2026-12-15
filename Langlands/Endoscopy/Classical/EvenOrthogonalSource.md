# Split coordinates and descent for the even orthogonal group

`Langlands.Endoscopy.EvenOrthogonal.sourceStatement` proves
[`SourceStatement`](EvenOrthogonalStatement.md) for every $m\geq 0$, every
characteristic-zero field $F$, every $d\in F^\times$ and every Galois extension
$K/F$ with a chosen $r\in K$ satisfying $r^2=d$. The proof works directly
with the [rational model](EvenOrthogonal.md) for AGIKMS §A.3. It imposes no
finiteness condition on the extension.

## Change of basis

Write $G$ for `gram m d`, $J$ for the split polar matrix, $C$ for
`changeBasis m r` and $E$ for `middleSwap m K`. Subscript $K$ denotes
entrywise extension of scalars. Expanding both vectors in the coordinate
basis identifies the rational pairing with $v^t G w$. Thus a rational
isometry has matrix $B$ with $B^t G B=G$. Conversely, given this identity
and invertibility, `realize` uses the linear equivalence $v\mapsto Bv$
to recover an element of `full m d`.

On the middle plane $C$ sends $(x,y)$ to $(x+ry,x-ry)$. These values
determine $x$ by addition and then $y$ since $2r\ne 0$. All other coordinates
are unchanged, so $C$ is invertible. The split polar pairing on this plane is

$$
(x+ry)(x'-ry')+(x-ry)(x'+ry')=2(xx'-dyy').
$$

Evaluating on coordinate vectors gives $C^tJC=G_K$. For $g$ with matrix $B$,
its split matrix $A$ satisfies $AC=CB_K$. This identity gives injectivity by
cancellation and faithfulness of scalar extension, and gives multiplicativity
by composition. Taking determinants and cancelling $\det C$ yields the
extension of the linear determinant of $g$. Negating $y$ before applying $C$
replaces $r$ by $-r$, just as exchanging the two middle rows of $C$ does.
Consequently $\epsilon$ has split matrix $E$.

## Rational image

For any $A$ put $D=C^{-1}AC$. If $D=B_K$, conjugating the equation
$A^tJA=J$ by congruence with $C$ gives $(B^t G B)_K=G_K$, equivalently
$B^t G B=G$. Both implications use invertibility of $C$.

For $\sigma\in\operatorname{Gal}(K/F)$, the equality $(\sigma r)^2=r^2$
gives two cases. Applying $\sigma$ to $AC=CD$ and using $E^2=1$ gives

| Value of $\sigma r$ | $\sigma C$ | Condition equivalent to $\sigma D=D$ |
|---|---|---|
| $r$ | $C$ | $\sigma A=A$ |
| $-r$ | $EC$ | $\sigma A=EAE$ |

Every rational isometry therefore satisfies the required conditions.
Conversely, under these conditions every entry of $D$ is fixed.
`InfiniteGalois.mem_range_algebraMap_iff_fixed` gives a rational preimage
of each entry, producing $B$ with $D=B_K$. Since $J^2=1$, the split
orthogonality equation forces $A$ to be invertible. Hence $D$ is invertible,
and $\det D=(\det B)_K$ shows that $B$ is invertible as well. Applying
`realize` and cancelling $C$ now recovers $A$ as a split matrix.

## Flag criterion inside the special orthogonal group

For $k\le m$, membership in `flag m F k` is equivalent to having all
coordinates of position at least $k$ zero. The forward implication follows
by induction on the span and the converse by coordinate expansion. After
extension to $K$, $C$ fixes each vector with this support. Its injectivity
also reflects this support condition. Applying $AC=CB_K$ to each initial
basis vector therefore identifies preservation of the common flag with
vanishing below the diagonal in the first $m$ columns of $A$. To pass from
inclusions of flag spaces to equality, the proof uses finite dimensionality
and invertibility.

Write $i^*$ for the index obtained by exchanging the two halves. Its position
is $2m+1-\operatorname{position}(i)$. The equation $A^tJ=JA^{-1}$ gives
$A_{ij}=(A^{-1})_{j^*i^*}$. Applying the initial-column criterion to the
inverse gives the zeros below the diagonal in the final $m$ rows of $A$.

Only $A_{RL}$ can still lie below the diagonal and be nonzero, where $L,R$
are the two middle indices in order. Isotropy of column $L$ gives
$2A_{LL}A_{RL}=0$. If $A_{LL}=0$, swapping the middle rows makes $EA$
upper triangular. It remains orthogonal since it represents $\epsilon g$.
For any upper triangular split isometry $T$, pairing columns $i$ and $i^*$
leaves just $T_{ii}T_{i^*i^*}=1$. The triangular determinant formula, using
the order induced by `position`, gives $\det T=1$ by multiplying over one
half of the indices. Yet $\det(EA)=-1$ since a single transposition changes
the sign and $g$ has determinant one. Thus $A_{RL}=0$. The converse follows
from the first $m$ columns alone. This argument also covers the binary case,
where the common flag imposes no conditions.
