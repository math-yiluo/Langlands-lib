# The class bijection on the covering Lie algebras with the forward Weyl action

The torus comparison in `DiagramForwardRestrictedShift` acts on
cocharacters by the inverse transpose of the character action. This
convention sends each coroot to the coroot indexed by the forward
Weyl permutation.

`DiagramForwardRestrictedClassesStatement` formulates (3)–(4) of
Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.4,
pp. 153–154, for a restricted shift as in `DiagramForwardRestrictedShift`.
Write $S\subset N$ for the two groups acting by conjugation and
$R\subset P$ for their preimages in the ambient simply connected
cover. They correspond respectively to the smaller and larger Levi
in the connected centralizer, and to the groups denoted by the
subscript $\mathrm{sc}$ there.

Over a field $F$ of characteristic zero with algebraic closure $K$,
assume $R$ is quasi-split. Use coordinates $(u,v,w)$ with regular
full ambient toral point, a rational central parameter $\bar Z$ for
$w$, and a nonempty rational locus $U$ for the barred point of
$(u,v)$. Write $C$ and $B$ for the comparisons of $U$ in the Lie
algebras of $R$ and $P$. The inclusion on those Lie algebras is $j$,
and the inclusion downstairs is $i$.

`IdentifiesClasses` requires $C$ to be nonempty and $j(C)\subset B$.
There is a central term $Z$ downstairs in the smaller group, with
$iZ$ the corresponding term in the larger group. The shifts $f,d$
by these terms satisfy $if=dj$ everywhere. Conjugation on the
covering Lie algebras is read on the shifted points using the
equivariance and injectivity in `DiagramLeviShiftStatement`.

For $X,X'\in C$, every element of $N(F)$ carrying $d(jX)$ to
$d(jX')$ is the image of an element of $S(F)$ carrying $fX$ to
$fX'$, and conversely. This gives injectivity on orbits and
identifies stabilizers by taking $X'=X$. Every $dY$ with $Y\in B$
is conjugate under $N(F)$ to some $d(jX)$, giving surjectivity.
The last clause passes a family of representatives through this map
with its index set unchanged.
