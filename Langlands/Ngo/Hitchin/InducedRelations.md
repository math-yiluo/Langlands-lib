# Integral matrices on powers of restricted units

Write $C(J)$ for `picardComponents Y J`. Let $J,K,W$ be smooth affine
commutative group schemes on $Y$ with coordinates $K=J^I$ and
$W=K^\Gamma$, for a finite set $I$ and a finite group $\Gamma$. Take an
additive equivalence $d:C(J)\simeq\mathbb Z$ and a basis $(b_i)_{i\in I}$
of a lattice $N$. `PowerCoordinates.latticeDegree` is the isomorphism
$$D:C(K)\longrightarrow N,\qquad x\longmapsto\sum_i d(C(\mathrm{pr}_i)x)b_i.$$

`column` constructs $c_n:J\to K$ by summing the coordinate inclusions with
coefficients given by $n\in N$. Projecting to a factor and using additivity
of `picardEvaluation` gives $D(C(c_n)x)=d(x)n$. Given $L\in\operatorname{End}(N)$
and $e:J\to J$, `matrix` constructs the endomorphism of $K$ whose restriction
to the $i$-th factor is $c_{L b_i}\circ e$. Decomposing into factors proves
that it acts on degrees by $L$ whenever $d\circ C(e)=d$.

`differences` assembles a map $W\to K$ with one such endomorphism minus the
identity on each factor. For $L_g=\rho(g)$ and degree-preserving $e_g$,
`PowerCoordinates.degreeRelations` verifies `DegreeRelations` for this map.
For a finite flat cover of finite presentation by a smooth proper integral
curve over an algebraically closed field, `UnitRestriction.degreeRelations`
uses the restricted units as $J$ and pullback by deck transformations as
$e_g$. Each transformation preserves degree by `degree_deckMap`. The
calculation only uses that each transformation lies above the base.

This constructs the relations on degrees in the induced group argument of
Ngô, *Fibration de Hitchin et endoscopie*, Lemmas 6.5–6.6, used for
*Le lemme fondamental pour les algèbres de Lie*, Proposition 4.10.3.
Right exactness on components is a separate hypothesis of `DegreeRelations.equiv`.
