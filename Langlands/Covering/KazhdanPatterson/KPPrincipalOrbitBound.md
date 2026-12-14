# Fixed vectors at the square of a principal level

`kpPrincipalOrbitBound` proves `KPPrincipalOrbitBoundStatement`. Let $O$ be a commutative local domain, $d=r+1$, and $K(s)$ the principal congruence subgroup of $\mathrm{GL}_d(O)$ modulo $(s)$. Suppose $s$ is a nonunit, $s\mid t$ and $t\ne 0$. Put $R=O/(t)$ and suppose the image $I$ of $(s)$ in $R$ is finite. Let $\psi:R\to\mathbb C$ have $\psi(0)=1$ and suppose $z\mapsto\psi(za)$ distinguishes all $a\in R$.

Take a complex representation $\rho$ of $K(s)$ with finite dimensional $K(t^2)$-fixed space. If it has a nonzero vector $v$ satisfying
$$
\rho(1+tX)v=\psi(\mathrm{tr}(\overline XJ))v
$$
for all $X$ over $O$, with $J$ the lower shift of size $d$ and reduction modulo $(t)$, then
$$
\dim \rho^{K(t^2)}\ \ge\ |I|^{d(d-1)}.
$$

## Proof

This specializes `kpWhittakerOrbitBound` to the principal congruence groups of `Conductor`. The element `PrincipalLayer.symbol` is obtained by writing the group element as $1+tX$ and reducing $X$. Cancellation by $t$ makes this independent of the witness. The symbol vanishes on $K(t^2)$ and is surjective. Indeed, arbitrary matrices lift entrywise, and $1+tX$ has determinant congruent to one modulo the nonunit $t$, hence invertible by locality.

Conjugation on the group induces ordinary matrix conjugation on the symbol. Each matrix congruent to one modulo $I$ lifts to $K(s)$ by lifting the entries of its difference from the identity to $(s)$ and using the same determinant argument. These properties give the conjugating elements in the orbit estimate. All vectors fixed over the zero symbol are fixed by $K(t^2)$, as required.
