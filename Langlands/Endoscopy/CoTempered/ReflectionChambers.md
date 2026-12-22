# The two chambers for the maximal reflection

`MainDiagram.ReflectionChambersStatement` is a derived continuation result
for AGIKMS, Theorem 6.5.1, Step 4 (pp. 115–117). It uses the Weyl
normalization of §1.7 and its decomposition into the same-Levi and left
translation factors of §A.6 (p. 151).

Fix a compact series $A$ on an exponential line, a lift $x$ preserving
its Levi, a Weyl quotient measure $\rho$ and a same-Levi quotient measure
$\nu$ carried to $\rho$ by the transport homeomorphism. Assume that the
Levi is closed and $\nu$ satisfies `ReflectionMeasure`. For an Arthur block $C$ and inversion
fields $I$, let $m,m_A,\kappa$ denote respectively the Weyl multiplier,
the same-Levi multiplier and the left translation scalar.

* A point presentation of $A$ gives a `Chamber` on $\Re s>c$ for some
  real $c$, with multipliers $m(s),m_A(s),\kappa(s)$.
* A point presentation of `flipLine A`, which replaces the character at
  $s$ by that at $-s$, gives a `Chamber` on $\Re(-s)>c$ for every choice
  of correction unit $\zeta$, with multipliers
  $\zeta m(-s),m_A(-s),\zeta\kappa(-s)$. The bound may change. For the
  return direction use the translated series and the literal inverse lift.
  The map $s\mapsto-\overline{s}$ then puts a sufficiently far right
  half-plane in this return chamber.

A `Chamber` supplies a Weyl intertwining family with a common denominator
in compact charts, given everywhere in the half-plane by the indicated
multiple of a realized integral. An `Entry` requires the same-Levi
integral formula for the entry from the inducing parabolic to its pullback
on a nonempty open subset of that half-plane, and a common denominator
for its normalized left translate. At least one such entry exists. For
**every** such entry its normalized left translate agrees with the Weyl
family on a punctured neighborhood of zero.

These conclusions do not specify the values at zero or require the other
entries of a witnessing family to satisfy multiplicativity or conjugation.
Each direction requires its own point presentation.
