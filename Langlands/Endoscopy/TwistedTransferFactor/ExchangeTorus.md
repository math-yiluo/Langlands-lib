# Moving torus directions for a two-factor exchange

`ExchangeTorusStatement` computes the moving determinant of an involution $b$ on an invariant subspace $T$ of $V$. If $T$ contains all fixed directions of the ambient action $a$ and is preserved by an involution $s$ anticommuting with $a$, this determinant is $2^{\dim\ker(1-a)}$.

Work over a characteristic zero field with finite dimensional spaces. The injective map $i:T\to V$ satisfies $ai=ib$. On $i(T)$ the sign change $s$ identifies the $-1$ eigenspace with the full fixed space of $a$. The quotient of $T$ by its fixed space identifies with the $-1$ eigenspace via $1-b$. On that eigenspace $1-b$ acts by multiplication by two. The ambient action need not square to the identity on all of $V$.

## Origin

This is a linear calculation for the ambient torus in the [fourth factor](Fourth.md). For an action exchanging two factors, changing the sign of the second Lie coordinate anticommutes with the action. When the hypotheses hold on the torus, its determinant supplies precisely the scalar in the [exchange determinant](ExchangeDeterminant.md). This calculation is derived from the two eigenspaces. The reference supplies the quotient convention for its application.

## Sources

- `kottwitz-shelstad-1999-foundations-twisted-endoscopy`, SHA-256 `1363bde68b000fe9dbd8677e6da5cc65cf28449abb4f026b34dbde8c3068d6f3`, §3.3 p. 28 for the ambient torus and §4.5 p. 46 for the fourth factor.
