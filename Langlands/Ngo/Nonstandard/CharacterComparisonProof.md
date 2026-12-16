# Character comparison after extension of scalars

`Langlands.Ngo.Nonstandard.characterComparison` proves
[`CharacterComparisonStatement`](CharacterLattices.md). It gives the linear
step in the split case of Ngô, *Le lemme fondamental pour les algèbres de
Lie*, §1.12.5 and proof of Lemma 1.12.6, pp. 24–25
(`ngo-2010-fundamental-lemma-published`, SHA-256
`63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`).
The comparison is from the characters of $B$ to those of $A$, as in the
proof of that lemma. We work over any commutative ring $R$ in which the two
indices $m_1,m_2$ are units. The proof takes no map from $\mathbb Q$ to $R$.

## Existence

Let $T=\psi^*$ be rational pullback and let $i_A,i_B$ denote rationalization.
Set $n=m_1m_2$. By [`clearedCharacterMaps`](DenominatorProof.md) there are
integral maps $f:X_B\to X_A$ and $g:X_A\to X_B$ such that
$$
i_A f=n T i_B,\qquad i_B g=n T^{-1} i_A.
$$
Composing and using injectivity of $i_A$ and $i_B$ gives $fg=n^2\mathrm{id}$
and $gf=n^2\mathrm{id}$ on the respective integral lattices.

Choose $u\in R$ such that $un=1$. Form the $R$-linear maps
$u(1\otimes f)$ and $u(1\otimes g)$.
`scaled_baseChange_comp` checks a composite on each pure tensor. For example,
on $r\otimes y$ with $y\in X_A$ the result is
$$
u^2(r\otimes f(g(y)))=u^2(r\otimes n^2 y)=r\otimes y.
$$
Here `tmul_nsmul_cast` turns repeated addition in the integral factor into
scalar multiplication by the image of the integer in $R$. Using the same
calculation in the other order gives the inverse identity.
`LinearEquiv.ofLinearMap` now yields the equivalence $e$.
If $T i_B(x)=i_A(y)$, then $f(x)=ny$ by injectivity of $i_A$. Hence
$e(1\otimes x)=1\otimes y$, as required by `IdentifiesCharacters`.

## Uniqueness

`IdentifiesCharacters.unique` uses only invertibility of $m_2$. For any
$x\in X_B$, the relative index formula puts $m_2 T i_B(x)$ in $i_A(X_A)$.
Choose $y$ representing this vector. Two comparisons satisfying the
intersection condition both send $1\otimes m_2 x$ to $1\otimes y$.
Cancelling the unit $m_2$ gives equality on $1\otimes x$. By $R$-linearity
they agree on every $r\otimes x$, hence everywhere by tensor product
extensionality.
