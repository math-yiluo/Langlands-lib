# A displacement invariant under coordinate substitutions

Let $p$ be the residue characteristic. Call a rational number tame if its
denominator is prime to $p$. Fix a rational position $v$ on the character
lattice and a set $R$ of roots. The space `Wild.directions` consists of root
restrictions of rational linear forms on the lattice which vanish at every
root with tame value under $v$. It has dimension at most the lattice rank,
by restricting all forms to the roots and using a basis of the lattice.

A substitution $f:R\to R$ changes the value of each root under $v$ by a tame
number, and pullback along $f$ induces an injective endomorphism of the space
of directions. Finite dimension makes this an automorphism. The induced
automorphisms form a finite group. Indeed, there are only finitely many
substitutions, and left multiplication in the finite monoid of such
automorphisms is injective and hence surjective. This argument allows
substitutions that fail to permute the roots.

For the group order and the existence of the invariant form, assume
`WaldspurgerGood N p` and `Module.finrank ℤ D.X ≤ N` for some $N$.
In particular, $N+2\le p$, so the dimension is at most
$\operatorname{rank} X\le N\le p-2$.

The group order is prime to $p$. As in `JointAction`, if an automorphism has
$p$th power one, the cyclotomic factor of degree $p-1$ cannot divide its
minimal polynomial, since the dimension is at most $p-2$. Its minimal
polynomial therefore divides $X-1$. Cauchy's theorem gives the assertion.

The same good prime and rank hypotheses allow us to apply
`exists_tamePoint_of_tame_roots` to the subset of roots in $R$ with tame
values. Subtract the resulting point from $v$. The restriction of the difference
is a direction congruent to $v$ at every root modulo tame numbers. So is
each of its translates, and hence so is their group average because the
group order is prime to $p$. Lifting this invariant average to a rational
form gives `Wild.exists_invariant`. In particular transport permutations
preserve its root values whenever their shifts are tame and $v$ is fixed.

This is a derived finite-dimensional averaging argument for use in the
comparison of full fixer actions.
