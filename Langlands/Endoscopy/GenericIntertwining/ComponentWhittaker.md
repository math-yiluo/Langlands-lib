# The two Whittaker coordinates on restriction

This is the algebra of AGIKMS, *Local intertwining relations and co-tempered
A-packets of classical groups*, arXiv:2410.13504v3, Lemma 2.1.1,
Remark 2.1.2 and the two-summand argument in Lemma 2.1.3, pp. 34–35.
It applies to algebraic functionals, in particular on smooth complex
representations in the nonarchimedean setting.

Let $U\le H\le G$. Write $D(\rho)$ for the space of $(U,\chi)$-functionals
of a representation of $G$, and $D_H(\sigma)$ for `componentSpace` on
an $H$-representation. The latter uses the same character via
$U\cap H\simeq U$. The equality `componentSpace_restrict` identifies
$D_H(\rho|_H)$ with $D(\rho)$ inside the same algebraic dual. This covers
the restriction step when $\rho|_H$ is irreducible.

Suppose $\epsilon^2=1$ and `Outer.Preserves` holds for $\epsilon,U,\chi$.
Take an intertwiner $j:\sigma\to\rho|_H$ satisfying
`Tempered.ConjugatePieces`, so $(x,y)\mapsto jx+\rho(\epsilon)jy$
is bijective. Then `Component.equiv` is the linear equivalence
\[
   D(\rho)\longrightarrow D_H(\sigma)\times D_H(\sigma),\qquad
   \ell\longmapsto(\ell j,\ell\rho(\epsilon)j).
\]
Indeed, given $(a,b)$ the inverse evaluates on the displayed vector as
$a(x)+b(y)$. In checking equivariance of the second coordinate, use
$u\epsilon=\epsilon v$ with $\chi(v)=\chi(u)$, obtained from the
preservation hypothesis by involutivity.

`Component.generic_iff` gives equivalence of nontriviality.
`Component.finrank` doubles the dimension when $D_H(\sigma)$ is finite
dimensional. In particular a one-dimensional space gives dimension two.
By `Component.pair_pullback` the outer action interchanges coordinates.
For $s^2=1$, `Component.signEquiv` identifies the $s$-eigenspace with
$D_H(\sigma)$ by projection to the first coordinate, with inverse
given in coordinates by $a\mapsto(a,sa)$. The decomposition of the
representation and any multiplicity-one theorem for the subgroup are
separate inputs.
