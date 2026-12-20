# Proof of the mixed block replacement

`Langlands.Endoscopy.CoTempered.mixedReplacement` proves
[`MixedReplacementStatement`](MixedReplacement.md). Write $d=2x+1$,
$t=2y+1$, $m=k+2$ and let $B$ be `natBlocks R.blocks.base`.
We use the decomposition of the tempered parameter on p. 132 of AGIKMS
and the two sides of the split on p. 135. The argument is entirely in
block coordinates.

## Deletion and positive lengths

Let $D$ consist of $k+1$ copies of $(\rho,d)$ and one copy of $(\rho,t)$.
At $(\rho,d)$ its count is $k+1$ if $d<t$ and $k+2$ if $d=t$.
Both are bounded by the given multiplicity $k+2$. Away from that block
the only possible deletion is one occurrence at $t$, supplied by the
membership hypothesis. Thus $D\leq\phi$, including the case where the
deletion exhausts the multiplicity at $d$.

Let $L$ consist of $k$ copies at $d-2$ if $d>2$ and be empty otherwise.
All blocks of $\phi-D$ have positive length because they belong to $\phi$.
Every block of $L$ has positive length by construction. Hence `PNat.toPNat'_coe`
recovers each original natural length after conversion to a positive
integer. It follows that $B=(\phi-D)+L$, so cancellation gives

$$ B+D=\phi+L. $$

If $d\leq j<t$, the deletion at $t$ misses $j$. At $j=d$ only $k+1$
copies are removed, leaving one. At every other such $j$ the deletion
count is zero. Hence each occurrence required by the membership assertion
has a representative in $B$.

## Degree and type

Apply the sum of the weights $(b,a)\mapsto (\dim b)a$ to the multiset
equality. Put $r=\dim\rho$, $n=d-2$ and $q=(t-d)/2$. The weight of $L$
is $krn$ even when $n=0$. Since $d=n+2$ and equal parity gives
$t=n+2+2q$, expansion in natural numbers gives

$$ (k+1)rd+rt = 2r(n+1)+2(k+1+q)r+krn. $$

Cancel $krn$ on the two sides of the weighted equality. The first term
on the right is the degree of the new mixed block $(\rho,n+1,2)$.
Adding it to the weight of $B$ gives the residual degree. The remaining
drop $2(k+1+q)r$ is positive because $r>0$. The ambient parameter adds
two copies of the GL degree since its Weil label is fixed by `dual`.
Swapping the two special linear factors preserves every summand of the
degree by commutativity of multiplication.

The surviving blocks inherit their type and self-duality from $\phi$.
The positive multiplicity at $d$ supplies the type test for $\rho$.
It also applies to $d-2$ by parity and to the mixed block since
$(n+1)+2-1=d$. The Arthur length is one on the tempered blocks and two
on the mixed block. The extra GL type hypothesis covers both ambient
copies, each with Arthur length one.

## Diagonal correction

Write $(b,a)$ for the GL block. Self-duality identifies the extension of
the diagonal with the diagonal plus two copies of $(b,a)$. The lemma
[`correction_add_pair`](NeighborSign.md) removes these copies from the
comparison at the same length $a$. For even $a$ both corrections are one.
For odd $a$ they depend only on the number of blocks over $b$, counted
with multiplicity.

The diagonal adds $(\rho,d)$ to $B$ and also $(\rho,d-2)$ when $d>2$.
If $b\ne\rho$, all changes are invisible to the count over $b$. If
$b=\rho$, the conditional parity hypothesis makes $d$ odd, hence $d>2$.
Writing $c$ for `baseCount` over $\rho$, the same multiset equality gives
$c(B)+k+2=c(\phi)+k$. The two diagonal blocks therefore restore the
original count. In particular the omitted length zero at $d=2$ never
enters the odd-length comparison over $\rho$.

This proves the correction identity in the statement. The identification
of representation-theoretic pairings and the gamma-factor comparison in
Lemma 7.6.2 are separate arguments.

## Source

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations
and co-tempered A-packets of classical groups*, arXiv:2410.13504v3,
`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`,
§7.6 pp. 132–133 and 135–136, with the correction formula in Corollary
4.4.5 p. 91 and the block shape of Corollary 4.5.3 p. 97.
