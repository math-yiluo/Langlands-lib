# One parabolic contribution with independent compact subgroups

`RelativeParabolicStatement` concerns a single pair of faces in the
[relative weight](RelativeWeight.md) for Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, II.1.5,
pp. 194–195. It is derived from the compact integration in Arthur,
*The local behaviour of weighted orbital integrals*, §6, (6.1)–(6.2),
pp. 250–252, using [parabolic integration](ParabolicIntegral.md) and
[Levi control](LeviControl.md). This module states the reduction without
proof. The group geometry, including a cover for the smaller orbit, is
an input.

Use a homomorphism $j:D\to G$ from the centralizer group and an equivariant
closed embedding of twisted spaces. The ambient orbit $P$ uses the unit
of a twisted coset with compact open subgroup $U.K$, on which its character
is trivial. `RelativeHeights` consists of an ambient system $K$ and a
centralizer system $H$, right invariant by $U.K$ and a compact open
subgroup $\kappa$ of $D$ respectively. The negatives of the latter heights
are positive orthogonal sets. Left translation by an element of a subgroup
$M$ containing the inner stabilizer $A$ shifts the heights in $D$ by a
single vector and those in $G$ by its projection. These identities are
required on chambers.

Fix faces $Q,V$ and a parabolic chart in $D$ with compact subgroup inside
$\kappa$. For $x=i(l)n$ in its Levi times radical, `RelativeHeights.OnFace`
requires that $H(x)$ agree with $H(i(l))$ on chambers above $V$. Above
$Q$, the projection of $K$ to the space of $Q$ must be additive under left
multiplication by $j(x)$ and have the same value there at $j(x)$ as the
projected $H(x)$ above $V$. Thus at $xk$ and an outer representative $g$
the projected difference equals the projected height of $j(k)g$. Denoting
the latter projection by $u(k)$, the factor $f(u(k))$ is locally constant
on the compact subgroup even for arbitrary $f$, by right invariance of $K$.

The theorem assumes compatible parabolic and quotient measures, triviality
of the restricted character on the radical and agreement on the Levi.
A Levi orbit must admit a `MovingOrbit.Cover` for every Schwartz–Bruhat
test. In general position near one its point must give the ambient point,
its scalar times the commutator Jacobian must be the ambient scalar, and
its weight must be the retained weight. `LeviControl` is required at the
corresponding centralizer point with character $\omega\circ j$.

For every $g$ and $f$, the conclusion identifies `relativeIntegrand` in
general position near one with a member of `parabolicTerms`, as functions
on $A\backslash D$. At a representative $x$ the function uses the ambient
test at the conjugate by $j(x)g$, the character at $j(x)$ and the relative
weight for $K(j(x)g),H(x)$. The outer factor $\omega(g)$ is separate.
The orbit in `parabolicTerms` uses the ambient scalar and the indicated
inner quotient measure. For the parabolic factorization, restrict the
conjugated unit and take `compactConstant` with coefficient $f(u(k))$.
For integrability, the subgroup

$$
\kappa\cap j^{-1}(g\,U.K\,g^{-1})
$$

is compact open, preserves the test by conjugation and acts trivially on
the character. Its right action preserves both heights in the formula.
The left action of $M$ preserves the relative weight by compatible shifts,
giving the invariances needed in `LeviControlStatement`.
