# Naturality of the character comparison

`Langlands.Ngo.Nonstandard.characterNaturality` proves
[`CharacterNaturalityStatement`](CharacterNaturality.md). It isolates the
linear compatibility used in Ngô, *Le lemme fondamental pour les algèbres
de Lie*, §§1.12.4–6, pp. 24–25, before taking symmetric algebras, Weyl
invariants and outer twists. The integral maps in the square may be
arbitrary. In particular, corresponding actions that commute with rational
pullback give equivariance when the two pairs coincide and the coefficient
map is the identity.

Write $\iota_E(x)=1\otimes x$ for `ratMap` on the character lattice $X_E$.
For the two rational pullbacks $\psi^*$ and $\chi^*$, let $e$ and $e'$ be
the prescribed comparisons over $R$ and $S$. Given $\varphi:R\to S$ and
integral maps $u:X_A\to X_C$ and $v:X_B\to X_D$, set
$$
F=(\varphi\otimes u)\circ e,\qquad G=e'\circ(\varphi\otimes v).
$$
All tensors are over $\mathbb Z$. Both maps are additive, so
`TensorProduct.inductionOn` reduces equality to the case $z=r\otimes x$.

## Clearing the second index

Put $L_1=\iota_A(X_A)$, $L_2=\psi^*\iota_B(X_B)$ and
$m=[L_2:L_1\cap L_2]$, the [second index](CharacterLattices.md) of $\psi$.
Since $\psi^*\iota_B(x)\in L_2$, `AddSubgroup.nsmul_relIndex_mem` puts its
$m$-fold multiple in $L_1$. Thus there is $y\in X_A$ with
$$
\psi^*\iota_B(mx)=\iota_A(y).
$$
Evaluating `CompatibleSquare` at $\iota_B(mx)$ gives
$$
\chi^*\iota_D(v(mx))=u_{\mathbb Q}\psi^*\iota_B(mx)=\iota_C(u(y)).
$$

## Evaluating the two composites

The helper `identifies_tmul` extends `IdentifiesCharacters` from coefficient
$1$ to any coefficient by linearity, using $r\otimes x=r\cdot(1\otimes x)$.
Apply it to the two integral pairs above. Since `TensorProduct.map` acts on
the two factors separately,
$$
\begin{aligned}
F(r\otimes mx)&=(\varphi\otimes u)(r\otimes y)=\varphi(r)\otimes u(y),\\
G(r\otimes mx)&=e'(\varphi(r)\otimes v(mx))=\varphi(r)\otimes u(y).
\end{aligned}
$$
By additivity and $r\otimes mx=m(r\otimes x)$ this is $mF(z)=mG(z)$.
The natural multiple in $S\otimes X_C$ is scalar multiplication by the
image of $m$ in $S$, so `IsUnit.smul_left_cancel` gives $F(z)=G(z)$.
This is the only cancellation. The argument takes the comparisons as given
and requires no invertibility in $R$.
