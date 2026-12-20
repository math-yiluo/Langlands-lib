# Restricting an ambient covering Levi

In Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.2,
pp. 148–150, the subscript $\mathrm{sc}$ for both $\bar M$ and
$\bar R$ refers to the ambient group $\bar G$. The same convention
is used in §5.4, pp. 153–154, when comparing the two stable classes.
`LeviCoverRestrictionStatement` isolates the group scheme compatibility
needed for the passage to the smaller Levi.

Work with groups carrying geometric pinnings over an algebraic closure
of a field $F$ of characteristic zero. Let $f:P\to N$ come from
the preimage of a split-torus centralizer in the simply connected
cover of the ambient derived group, in the sense of `IsAmbientLeviCover`.
For any $F$-cocharacter $\chi$ of $P$, let $i:R\to P$ and $j:S\to N$
represent the centralizers of $\chi$ and $f\circ\chi$ respectively.

The assertion is that the subgroup functor of $R$ is the full inverse
image of that of $S$ under $f$. There is a unique $q:R\to S$ with
$j\circ q=f\circ i$ satisfying `IsAmbientLeviCover`. This last predicate
includes a realization of $S$ by a split-torus centralizer in an ambient
group. The inverse image equality records the compatibility with the
given larger covering Levi. No surjectivity of $q$ on $F$-points is
required.
