# The pinned lifts of arbitrary GL block permutations

`Langlands.Endoscopy.ClassicalTits.Linear.block` proves
[`BlockStatement`](TitsLinear.md) for the existing parabolics and lifts of
[`BlockModels`](../GenericIntertwining/BlockModels.md). Let $F$ be the
p-adic field of matrix entries, $B$ a block shape of size $n$, and $b(i)$
the zero-based index of the block containing coordinate $i$.

## The level and its split center

The positive coroots of $\mathrm{GL}_n$ are $e_i-e_j$ with $i<j$. Their
pairings with the level $H_i=-b(i)$ are $b(j)-b(i)\geq 0$ since the block
index is monotone. The Galois action is trivial, so the level is standard.
The pairing vanishes precisely for indices in the same block. Thus
`pos_iff` describes the positive Levi coroots by the ordered pairs within
blocks.

If $x$ belongs to `splitCenter`, pairing it with each such coroot gives
$x_i=x_j$ throughout each block. In `realizes`, multiplicativity of integral
powers gives a homomorphism

$$c_x(t)=\operatorname{diag}(t^{x_i})_{i=0}^{n-1},\qquad t\in F^\times.$$

The diagonal matrix lies in the block Levi. Left and right multiplication
by it scale the $(i,j)$ entry of a Levi element by $t^{x_i}$ and $t^{x_j}$,
respectively. These agree within a block, and the entry vanishes between
blocks. This gives commutation for all $t$, including centrality at $-1$.
In type A the torus exponents are exactly $x_i$. The frame reads the
underlying matrices faithfully and its connected subgroup is all of GL.
These facts verify `Frame.Realizes`.

## Transport of the two Borel pairs

Write $C=\sigma B$ and $a=\mathrm{coordinatePerm}(B,\sigma)$. The target
shape reads the old blocks in order $\sigma^{-1}$, so $a$ moves block $k$
to block $\sigma(k)$. By `isMinimalRepresentative_blockPermutation`, both
$a$ and its inverse preserve order within the respective blocks. Therefore
`ordered_pair` gives

$$
i<j\ \text{and}\ b(i)=b(j)
\quad\Longleftrightarrow\quad
a(i)<a(j)\ \text{and}\ b_C(a(i))=b_C(a(j)).
$$

The signed action has no flips and sends $e_i-e_j$ to
$e_{a(i)}-e_{a(j)}$. The equivalence proves that its image on positive Levi
coroots is precisely the target set, giving `relative`.

Let $u$ be the representative of `BlockModels.weyl F B σ`. Its `carries`
property transports the Levi. `titsLift_conj_entry` computes the entry of
$umu^{-1}$ at $(a(i),a(j))$ as the entry $m_{ij}$ times two signs. Thus
vanishing is equivalent at these positions. Diagonality is preserved in
both directions by bijectivity. For upper triangularity, entries between
distinct blocks vanish already, and the equivalence above handles the
entries within each block. This proves `based`.

## The column signs and the product

The type A identity [`Unitary.matrix_eq_lift`](TitsUnitaryProof.md) applies
to every valid type A action over $F$. With no flips the crossing number of
column $i$ is exactly

$$d_i=\#\{j>i:a(j)<a(i)\}.$$

The prescribed matrix therefore sends the $i$th basis vector to
$(-1)^{d_i}e_{a(i)}$. This identifies it with $u$ in `weyl_matrix`.

For a second block permutation $\tau$ on $C$, put
$b'=\mathrm{coordinatePerm}(C,\tau)$. The identity `coordinatePerm_mul`
gives the permutation $b'a$ for $\tau\sigma$, and every flip bit remains
false. This proves `action_mul`. Write $v$ for the second representative
and $w$ for the direct lift of $\tau\sigma$. The three matrix identities,
the two relative actions, standardness of the levels and the realization
of the source center now give `Correction` by the last clause of
[`productLaw`](TitsProductProof.md). In the source lattice the exponent is

$$x=\sum_{r>0,\ ar<0,\ b'ar>0}r,$$

where $r$ runs over absolute coroots. The product law gives $vu=w c_x(-1)$.
The `LiftProduct` convention writes $w=vu z$, so its central factor
satisfies $z^{-1}=c_x(-1)$ and $z^2=1$. No length condition enters the
argument.

The Borel pair and the convention for $z$ are those of Atobe, Gan, Ichino,
Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered
A-packets of classical groups*, arXiv:2410.13504v3, §1.7, Lemma 1.7.1.
The formula with the factor on the right of $w$ is the one in Appendix
A.6, p. 153 (`agikms-2410-13504-v3-pdf`). The proof specializes the
Library's matrix and lattice product law to the block model.
