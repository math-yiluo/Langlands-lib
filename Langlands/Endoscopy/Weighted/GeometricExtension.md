# Passage to the geometric orbital dual

`Langlands.Endoscopy.Weighted.Unramified.GeometricExtensionStatement`
is a conditional form of the support extension in C. Mœglin and
J.-L. Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1 (2016), II.4.4–8 pp. 304–309. It uses the conventions of
I.6.1 pp. 156–157, II.1.5(3) p. 196, II.2.2 pp. 261–262 and
II.4.1–3 pp. 300–304 (`moeglin-waldspurger-2016-twisted-stabilization-1`,
SHA-256 `2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`).

## Supports

Fix a family of `RegularData` over a nonarchimedean local field $F$ of
characteristic zero. The regular hypothesis `OnRegular` is the equality
of the two scalar sums at every regular parameter of every specified
datum. For one such datum $P$, `GermSupports` gives a pair of filters
for each class $c$. The stable geometric space is the sum of the duals
of the local test quotients for the stable filters. Its equisingular
subspace uses only classes satisfying `equi`. The ordinary space is the
corresponding sum for the source filters. Each sum is algebraic, so a
given distribution involves only finitely many classes.

The source local quotients are finite dimensional, as are the stable
ones at equisingular classes. Matching rows obey the support bound and
the regular locus detects the stable local quotient. At equisingular
classes `local_germs` supplies the ordinary expansions and the vanishing
of the proper Levi germs for both the original and the translated
auxiliary terms, with the lift compatibilities of `LocalComparison`.
`EquisingularExtensionStatement` concludes that the transpose of test
transfer preserves the indicated support sums and the two forms agree
on the equisingular subspace. This is the linear extension of the local
comparison of II.4.5(3) after identification of the regular sums.

## General position

`Deformations` specifies two tori, root sets $S,S'$ and a homomorphism
$\xi$ given by the integral matrix $D$. It requires `TwistRoots`, including
injectivity on real characters, residue characteristic $p>5$, and pullback
of each target character to an orbit norm or twice such a norm, with
orbit lengths prime to $p$. `SmallRootCoordinates` on $S$ permits
separation of constants. The ordinary descent diagram covers the ordinary
geometric space. It has unit-test descent, the deformation estimate on
generators, and shift stability. Each auxiliary node has `ShiftData` for
every stable geometric distribution. In particular the finite central
coset decomposition works near one and the lifts intertwine the shifts
there. The `generic` field requires equisingular support of the shifted
distribution and commutation of transfer with translation for $a$ near
one with $\alpha(a)\ne1$ for every $\alpha\in S$. The neighborhood may
depend on the distribution.

Write $T^*$ for transfer of distributions. `GeometricExpansionsStatement`
asserts, independently of `OnRegular`, that for every stable geometric
$\delta$ the two functions
$$
 a\longmapsto r^{\mathcal E}(\xi(a)\delta),\qquad
 a\longmapsto r(a T^*\delta)
$$
have expansions on the source torus with constants
$r^{\mathcal E}(\delta)$ and $r(T^*\delta)$ respectively. Here $r$ is
the unit-test weighted form and $r^{\mathcal E}$ uses the sum over
elliptic lifts with the center ratios of `EndoscopicLifts`. The two
expansions use the same coordinate radius. This formulation combines
ordinary descent and stable subtraction with pullback of the stable
expansion along $\xi$.

`WeightedIdentityStatement` assumes `OnRegular`. It gives generic equality
of the displayed functions and equality of the two unshifted values on
the entire stable geometric space. The intermediate equality uses the
equisingular comparison on translated distributions. The last equality
uses uniqueness modulo a power saving and separation of constants, so
no evaluation of a logarithm at the identity is required.

## Scope of the geometric application

In MW II.4.1 the standing assumptions are I.6.1(1)–(4) and (Hyp). Over
$F$ as above, $G$ is quasi-split and splits over an unramified extension,
$\mathbf a$ is unramified by inflation, and the twisted space has a
hyperspecial subspace in the sense of I.6.1(a),(b), including the
pinning condition over the maximal unramified extension. The bound is
$p>N(G)e_F+1$ with the absolute ramification index $e_F$. The Levi is in
good position for the chosen hyperspecial subgroup, the Levi datum is
elliptic and unramified, and the hyperspecial groups have mass one.
The Lean implication uses the listed orbital, root, support and descent
hypotheses directly. Applying it in this scope requires realizing those
inputs, identifying the local duals with the intended geometric
distributions, and supplying the regular theorem in the specified family.
The numerical conditions in `TwistRoots` alone do not assert (Hyp).
