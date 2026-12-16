# Clearing the two character maps

`Langlands.Ngo.Nonstandard.denominator` proves `DenominatorStatement` from
[CharacterLattices](CharacterLattices.md). The construction makes explicit a
consequence of the index test in Ngô, *Le lemme fondamental pour les algèbres
de Lie*, Definition 1.12.1 and §1.12.5, pp. 23–24
(`ngo-2010-fundamental-lemma-published`, SHA-256
`63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`).

Let $i_A,i_B$ be the maps $x\mapsto 1\otimes x$ into the respective rational
character spaces. Put $T=\psi^*$, the pullback from $B$ to $A$. In the first
rational space let $L_1=i_A(X_A)$ and $L_2=T i_B(X_B)$. Write
$m_i=[L_i:L_1\cap L_2]$ and $n=m_1m_2$.

`clearedCharacterMaps` produces integral linear maps $f:X_B\to X_A$ and
$g:X_A\to X_B$ satisfying
$$
i_A f=n T i_B,\qquad i_B g=n T^{-1} i_A.
$$
This part of the proof is independent of the prime. By
`AddSubgroup.nsmul_relIndex_mem`, multiplying an element of $L_2$ by $m_2$
puts it in $L_1$. Multiplication by $m_1$ keeps it there. In the other
direction, multiply an element of $L_1$ first by $m_1$ and then by $m_2$ to
obtain an element of $L_2$. Applying $T^{-1}$ gives the required membership
in the image of $i_B$.

To lift each multiple, `liftMultiple` chooses an integral preimage for every
input. `characterRatMap_injective` follows from flatness of the free
character lattice over $\mathbb Z$ and injectivity of $\mathbb Z\to\mathbb Q$.
It lets us check additivity of the chosen lifts after rationalization, where
it follows from additivity of the rational maps. An additive map of abelian
groups is $\mathbb Z$-linear. Finally, if `GoodPrime ψ p` holds, primality
and $p\nmid m_1$, $p\nmid m_2$ give $p\nmid n$.
