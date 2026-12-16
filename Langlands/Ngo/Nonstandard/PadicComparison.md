# Character lattice indices and equality of p-adic spans

`Langlands.Ngo.Nonstandard.padicComparison` proves
[`PadicComparisonStatement`](CharacterLattices.md) for every rational isogeny
of based root data and every prime $p$. It compares the two index conditions of
Ngô, *Le lemme fondamental pour les algèbres de Lie*, §1.12.5, p. 24
(`ngo-2010-fundamental-lemma-published`, SHA-256
`63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`),
with the isogeny clause of Halleck-Dubé, *The weighted fundamental lemma for
non-split groups*, Definition 17.4, p. 172 (`halleck-dube-2611-26750-v1`, SHA-256
`c02813f2fa918d3256c7032d4e903f56e5612eaf16266b742e95334bff4b4aed`).
The proof only uses the rational character equivalence and the finite free
character lattices. No Weyl order, height or monodromy condition enters.

## One index and one inclusion

For an additive subgroup $H$ of a rational vector space $V$, write $S(H)$ for
the $\mathbb Z_p$-span of $1\otimes H$ in $\mathbb Q_p\otimes_{\mathbb Q}V$.
Let $L$ be the image of a finite free abelian group $M$ under
$f(m)=e(1\otimes m)$, where $e:\mathbb Q\otimes_{\mathbb Z}M\simeq V$
is a rational linear equivalence. Let $K$ be the image of a finitely generated
abelian group under an additive map $g$. The lemma `index_iff_span_le` proves
$$
p\nmid [K:K\cap L] \quad\Longleftrightarrow\quad S(K)\subseteq S(L).
$$
The order of the arguments in Lean is `L.relIndex K`.

For the forward implication, write $d=[K:K\cap L]$. By
`AddSubgroup.nsmul_relIndex_mem`, each $y\in K$ satisfies $dy\in L$.
Hence $d(1\otimes y)$ belongs to $S(L)$. Since $d$ is a unit in $\mathbb Z_p$,
so does $1\otimes y$. These elements generate $S(K)$.

For the reverse implication, choose an integral basis $b$ of $M$ and let
$c_i=e(1\otimes b_i)$. For $x\in K$ write $x=\sum_i q_i c_i$.
The lemma `coord_coprime` extends the basis $c$ to $\mathbb Q_p$ and views
each coordinate function as $\mathbb Z_p$-linear. On $1\otimes f(m)$ the
$i$-th coordinate is the image of the integer $b_i^*(m)$. The inverse
image of $\mathbb Z_p\subset\mathbb Q_p$ under this coordinate function
is a submodule, so it contains all of $S(L)$. In particular it contains
$1\otimes x$. Thus $|q_i|_p\le 1$, and `PadicInt.isUnit_den` makes the
denominator of $q_i$ in lowest terms a unit in $\mathbb Z_p$.

In `clear_of_mem_span`, the product $n$ of these denominators is prime to $p$
and each $nq_i$ is integral. Since $c_i=f(b_i)$, we get $nx\in L$.
The integer $n$ can depend on $x$. Consequently each class in $K/(K\cap L)$
is killed by some positive integer prime to $p$. The quotient is finitely
generated and torsion, hence finite. If $p$ divided its order, Cauchy's
theorem would give a class of order $p$. Its order would then divide the
prime-to-$p$ integer killing it, a contradiction. This proves `not_dvd_relIndex`.

## The two character lattices

Work in $V=X_{A,\mathbb Q}$ with $L_1=1\otimes X_A$ and
$L_2=\psi^*(1\otimes X_B)$, using the pullback from $B$ to $A$.
Taking $L=L_2$ and $K=L_1$ gives the `firstIndex` criterion
$S(L_1)\subseteq S(L_2)$ via `ψ.pull`. Interchanging the lattices and
using the identity equivalence gives the `secondIndex` criterion
$S(L_2)\subseteq S(L_1)$. Together these are precisely the equality in
`Isogeny.LatticeCompatible`. In the converse direction `[Fact p.Prime]`
supplies the primality conjunct of `GoodPrime`.
