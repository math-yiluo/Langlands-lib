# The single place in the geometric splitting

`SinglePlace.Statement` isolates the finite-dimensional argument leading to
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
X.7.2, p. 1229, (2). It concerns a fixed proper global Levi and compares two
expansions with the same splitting coefficients. In the application the rows
are the invariant and endoscopic local weighted integrals on the appropriate
constant terms. Their equality for every proper ambient Levi is the local
induction hypothesis of X.7.1, p. 1225. Here their values are scalars, supplied
independently of the tuple at the other places. The result assumes no equality
of the two full local integrals.

## Quotient coordinates and measures

Use the direct sum in VI.1.4, p. 597, preceding (1), with bottom family
$\tilde M_V$. See also VI.1.9, p. 603, (1) for its use with weighted orbital
integrals $J$. In `System`, `D` models the nonzero global relative space
$\mathcal A_{\tilde M}/\mathcal A_{\tilde G}$. The finite ordered set `L v`
runs from $\tilde M_v$ to $\tilde G_v$. Write `Z v l` for the local quotient
$\mathcal A_{\tilde M_v}/\mathcal A_l$. Only the bottom has zero quotient.
`project` models localization followed by projection, with injectivity at
the top as an explicit hypothesis. Dividing the ambient direct sum by the
local summands for a tuple $l$ leaves exactly these quotients. Thus the
complement condition becomes bijectivity of `diagonal l` from `D` to the
product of the quotients. The condition `Active v` says that the top map is
onto. The statement equates it with equality of **relative** dimensions.
The local split component of $\tilde G_v$ can itself grow, as noted in VI.1.4.

`weight` uses Euclidean product and quotient measures. It is zero when the
complement condition fails. Otherwise it expresses the measure of the right
side of the direct sum transported to the left, relative to the measure there,
after dividing out the local summands. In these coordinates that density is
the reciprocal Gram volume of the images of a global orthonormal basis.
`Compatible` explicitly chooses the inner products so the top maps at active
places are isometries. This is a normalization hypothesis in view of the
measure choices in VI.1.3, pp. 595–596. No assertion of automatic compatibility
for arbitrary local measures is needed.

## Difference of the expansions

For any tuple with a top entry at $v$, the diagonal map is bijective exactly
when $v$ is active and all other entries are bottom. With compatible measures
such a tuple has coefficient one. The difference of the expansions is then

$$
\sum_{v\ \mathrm{active}} (r_v(\top)-s_v(\top))
    \prod_{w\ne v} r_w(\bot).
$$

This calculation takes the splitting expansions as its starting point.
The splitting identities for the invariant and endoscopic distributions,
the realization of their relative spaces and the subsequent cuspidality and
epsilon arguments are separate from this result.
