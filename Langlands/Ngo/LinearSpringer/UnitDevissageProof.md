# The unit dévissage of the linear local Picard group

`Langlands.Ngo.LinearSpringer.unitDevissage` proves
[`UnitDevissageStatement`](UnitDevissageStatement.md). Let $P$ be monic over
$O=K[[t]]$, put $B=O[x]/(P)$ and $E=K((t))[x]/(P)$, and let $B^\flat$ be the
integral closure of $O$ in $E$. Write $H$ and $N$ for the images of $B^\times$
and $(B^\flat)^\times$ in $E^\times$, respectively. The theorem gives the group
sequence
$$
 1\longrightarrow N/H\longrightarrow E^\times/H
 \longrightarrow E^\times/N\longrightarrow 1
$$
with the last quotient presented by any surjection $v:E^\times\to A$ onto a
commutative group with kernel $N$.

This is the group-theoretic part of Ngô, *Le lemme fondamental pour les algèbres
de Lie*, Publ. Math. IHÉS **111** (2010), §3.6.2, p. 46
(`ngo-2010-fundamental-lemma-published`, SHA-256
`63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`). The
argument does not require a description of $A$ by valuations.

## Descent and kernel

Monicity makes $B$ finite over $O$, so `orderToNormalization P hP` factors the
order map through $B^\flat$. Mapping a unit along this factorization gives the
same unit of $E$ by definition. Thus `orderUnits_le_normalizationUnits` proves
$H\subseteq N$.

Now $H\subseteq\ker v$. The homomorphism `QuotientGroup.lift` sends $[e]$ to
$v(e)$ and is surjective since a preimage $e$ for $v$ supplies a preimage $[e]$
for the lift.

To compute the kernel, take a representative $e$. Its class lies in the kernel
exactly when $e\in N$, in which case $e$ witnesses membership in the image of
$N$ under the quotient map. Conversely, if $[e]=[e']$ for $e'\in N$,
`QuotientGroup.eq` gives $(e')^{-1}e\in H\subseteq N$. Multiplying by $e'$
gives $e\in N$. This identifies the kernel with the subgroup image used in the
statement.
