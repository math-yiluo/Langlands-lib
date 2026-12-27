# Cuspidal representatives from elliptic expansions

Mœglin–Waldspurger, vol. 1, I.5.2 (3), pp. 122–123, compare two
notions of cuspidality for localized tests. Section I.5.5 (2), p. 130,
gives the stable version. The comparison in I.5.9 (1)–(2), p. 139,
uses this identification of the local cuspidal space. The following
conditional construction treats the matching step in terms of Taylor
coefficients.

Let $C$ be a submodule of orbital tests. Let $L$ be a submodule
containing both $C$ and the germ kernel at $S$. In the intended
application $C$ is the global cuspidal subspace and $L$ is the pullback
of the joint kernel of the proper local restrictions. These inclusions
then express global cuspidality and descent of the restrictions.

An `EllipticFamily` consists of finitely many
[elliptic pieces](ChamberElliptic.md). Each chart direction has nonzero
weight on at most one piece. Assume the polynomial lifting property in
$C$ for each piece. For $x\in L$ assume also the agreement of normalized
expansions within each piece and `FlatOutside`, vanishing of the entire
Taylor expansion on every direction with all weights zero.

1. `one_degree` sums the tests realizing a single degree on the pieces.
   At any direction the sum reduces either to the unique nonzero
   contribution or to zero. It agrees with $x$ in this degree and
   vanishes in all other degrees.
2. `match_orders` sums these tests through a chosen order. Equality of
   each homogeneous term on the open set of directions implies equality
   on the whole chart space by real analyticity.
3. `realize` uses [ChamberSubspace](ChamberSubspace.md), assuming a
   chamber atlas with a smooth parameter and a separated complete first
   countable stage. The subspace $C$ must be stable under smooth
   parameter multipliers with closed preimage on that stage. We obtain
   a single $y\in C$ with the same localization as $x$.
4. Subtracting $y$ gives the reverse inclusion needed in `localized`
   for $C+\ker(\operatorname{loc}_S)=L$.

The finite family can be empty. In this case `FlatOutside` requires all
the coefficients of $x$ to vanish, and zero is a representative. The
result leaves the geometric verification of the hypotheses open.
