# Generic characters detect nilradical intersections

`ParabolicPair.GenericStabilizer` is an infinitesimal stabilizer criterion for real
Whittaker functionals. Let $B$ be minimal, $P$ any parabolic pair, and $g$ any
group element. A real linear form $f$ on the Lie algebra defines a character at
the Lie algebra level on $\mathfrak n_B$ when it vanishes on brackets there.
Assume its restriction to every simple restricted root space is nonzero.
If $\mathfrak n_B\cap\operatorname{Ad}(g)\mathfrak n_P$ is nonzero, then $f$
is nonzero on this intersection.

This criterion isolates the stabilizer obstruction in the determination of
Whittaker functionals on the open cell. It comes from `PrincipalBracketPairing`.
If the restriction were zero, extend the form on $\mathfrak n_B$ to vanish on
the conjugated nilradical and represent it by the invariant trace form. Bracketing
with the representative preserves the intersection and reduces the least
occurring positive degree, which is impossible. Minimality of $B$ enters because
a nilpotent element of its parabolic algebra lies in its nilradical.
