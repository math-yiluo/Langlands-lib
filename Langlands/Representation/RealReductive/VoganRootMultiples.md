# Multiples of restricted roots in a minimal pair

The normalization of `VoganRealRootTriple` gives a real $\mathfrak{sl}_2$ triple with
neutral element the coroot. To prove `coroot_integral`, raise a vector of a second
root space repeatedly in the adjoint representation. The nonzero iterates have
distinct weights, so there is a last nonzero iterate. Its weight is a natural number
by the primitive vector theorem for $\mathfrak{sl}_2$. Subtracting twice the number of
raising steps gives integrality. This is the real restricted-root version of the
raising argument in `CartanRootMultiplicity`.

If $\alpha$ and $r\alpha$ are roots and $r>2$, evaluating $\alpha$ on the normalized
coroot for $r\alpha$ gives the integer $2/r$ strictly between zero and one. Thus
$3\alpha$ is absent, and if $2\alpha$ is a root then $\alpha$ is reduced.

For $Y$ of weight $2\alpha$, let $E,F,H$ be the triple of $\alpha$. Then $[E,Y]=0$
and $[E,[F,Y]]=[H,Y]=4Y$. The two factors $E$ and $[F,Y]/4$ both have weight
$\alpha$, proving `double_root_bracket`. This accounts for doubled root spaces when
using the generators attached to reduced roots in the compact fineness condition.
