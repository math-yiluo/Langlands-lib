# Rational classes over a unipotent orbital label

Let $a$ be a rational representative $x$ with semisimple part $s$ in
component $i$ of a global K-group $G$ over $F$. Write $u=s^{-1}x$.
`RationalOrbit.unipotentFactorClass` remembers $i$ and the conjugacy
class of $u$ in the full product $G_i(F_S)$ of local groups.

The comparison is derived from J. Arthur, *A stable trace formula I.
General expansions*, §2, pp. 26–29, especially $(G,S)$-equivalence,
(2.4) and (2.6). The levels are hyperspecial outside $S$ in the sense
of `HyperspecialOutside`. As part of `RationalOrbit`, $S$ contains the
archimedean places and $x,s$ are bounded outside $S$.

Suppose the projected orbital label is unipotent. Then $s$ comes from
a rational central unit by `RationalUnipotentOrbitStatement`. For such
semisimple parts, rational conjugacy of semisimple elements in a fixed
component is equality. The neutral centralizer is the whole group, so
the unipotent comparison in $(G,S)$-equivalence uses full local
conjugacy. Dividing by translations by rational central units removes
the choice of $s$. The component tag matters even when two components
are geometrically isomorphic.

`UnipotentClassStatement` asserts the following consequences.

* The semisimple part is elliptic in the split-component sense. The
  orbital label is elliptic and admissible.
* The indicator in (2.4) is one. Every subgroup of the rational
  component group has order one, including the stabilizer in (2.4).
  Separately, the rational translation stabilizer of the semisimple
  class is trivial. This already rules out every nonidentity stabilizer
  of the simultaneous class in (2.6).
* For two such representatives, equality of their orbital labels is
  equivalent to equality of their tagged full local unipotent classes.
* There is a representative of the same label with rational point $u$
  in component $i$ and semisimple part $1$. Its conjugacy class meets
  the outside levels exactly when that of $x$ does.

The last test concerns the entire representative. The indicator in
(2.4) tests the semisimple part alone. The assertion preserves the
former test without assuming it always succeeds.
