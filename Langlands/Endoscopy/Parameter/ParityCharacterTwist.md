# Character twists and conjugate parity

`Langlands.Endoscopy.Parameter.parityCharacterTwist` proves
[`ParityCharacterTwistStatement`](ParityComparisonStatement.md). Write
$\rho'(g)=\chi(g)\rho(g)$ and $\kappa=\chi(d)$. The character hypothesis gives
$\chi(c(g))\chi(g)=1$. At $g=d$, the equality $c(d)=d$ gives $\kappa^2=1$,
so $\kappa=1$ or $-1$.

## The same witnesses work in both directions

For unsigned duality, fix an invertible matrix $A$. Evaluate the inverse of
$\rho'(c(g))$ at the inverse group element. Since
$\chi(c(g)^{-1})=\chi(g)$, the twisted intertwining equation is
$$
\chi(g)\,A\rho(g)=\chi(g)\,(\rho(c(g))^{-1})^t A.
$$
Cancelling the nonzero scalar gives exactly the original equation for $A$.

For parity, fix a bilinear form $B$. Its nondegeneracy is unchanged, and
bilinearity gives
$$
 B(\rho'(c(g))x,\rho'(g)y)
 =\chi(c(g))\chi(g) B(\rho(c(g))x,\rho(g)y)
 = B(\rho(c(g))x,\rho(g)y).
$$
In the symmetry condition the twist contributes a second copy of $\kappa$,
so
$$
 (\varepsilon\kappa) B(y,\rho'(d)x)
 =\varepsilon\kappa^2 B(y,\rho(d)x)=\varepsilon B(y,\rho(d)x).
$$
Also $(\varepsilon\kappa)^2=\varepsilon^2$, so membership in $\{1,-1\}$
is equivalent for both scalars. This proves the equivalence of `HasParity`
at the shifted and original scalars for every $\varepsilon\in\mathbb C$.

## Determinant

For every $g\in\Gamma$, multiplicativity and
`Matrix.GeneralLinearGroup.det_scalar` give
$\det\rho'(g)=\chi(g)^N\det\rho(g)$, since `Fin N` has cardinality $N$.
Extensionality gives equality of the two characters on all of $\Gamma$.

## Relation to Mok

Mok, `mok-1206-0882-v5`, §2.1 p. 9 (2.1.7)–(2.1.8) and §2.2 pp. 11–12
(2.2.3)–(2.2.8), uses $c(g)=w_c^{-1}gw_c$ and $d=w_c^2$. Substituting
$c(g)$ for the argument in (2.1.7) gives the character hypothesis here.
Taking $\varepsilon=(-1)^{N-1}$ recovers the parity shift in the forward
argument of Lemma 2.2.1. The proof above treats the underlying group
representations and derives the determinant identity separately.
PDF SHA-256 `48be19203a9dc55ffc6df58f68e391490c8411afb0af6d72aa7edb8c5d6136df`.
