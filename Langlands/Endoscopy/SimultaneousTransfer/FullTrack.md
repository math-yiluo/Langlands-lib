# Constancy along a family of regular orbits

`Source.FullTrack.constant` gives a geometric sufficient condition for local
constancy of the normalized [full-centralizer integral](MatchingRows.md)
in the matching formula of Mœglin–Waldspurger, *Stabilisation de la formule
des traces tordue*, I.2.4, pp. 34–35. The criterion is derived here for use
on regular families in local transfer (see also pp. 60 and 98–99).

Fix a locally compact parameter space $T$, a point $a$ and a family of
regular elements $p(t)$. The data `Source.FullTrack` specify a subgroup $H$
centralizing every $p(t)$ and fixed orbit measure data for $H$. Near $a$
the pair of full centralizer and orbit measure data must equal this fixed
pair. We require properness of
$$
T\times H\backslash G(F)\longrightarrow T\times\widetilde G(F),
\qquad (t,Hx)\longmapsto (t,x^{-1}p(t)x),
$$
and continuity at $a$ of the moving determinant of the adjoint differential,
with nonzero value there. Properness is a hypothesis on the family together,
stronger than properness of each orbit separately.

For a Schwartz–Bruhat test $f$, `uniform_test` first restricts $t$ to a
compact neighborhood of $a$. The inverse image of this neighborhood times
the closed support of $f$ projects to a compact set of cosets. Outside it
both test values vanish. On it the equality of the values at $t$ and $a$
holds uniformly near $a$ by local constancy and the tube lemma.
After identifying the two measure data, the integrands therefore agree
at every coset. The weight $\omega(x)$ is fixed, and if $\omega$ is
nontrivial on $H$ both integrands are zero by definition. Finally the
normalized absolute value of the moving determinant is locally constant
at the specified nonzero value. The resulting neighborhood may depend on $f$.
