# Rational characters and the boundedness condition

`TorusRationalCharactersStatement` translates the principal tensor
conditions in `TorusPointVanishingStatement` into tests on a torus.
It is a derived comparison for Arthur, *A stable trace formula III*,
§8, Lemma 8.1, pp. 118–124.

Let $E/F$ be a Galois extension of number fields over which the affine
torus $T$ splits. Write $D=X_*(T_E)$ and $X=X^*(T_E)$. Let $y\in T(F)$
and let $a$ be a Galois invariant tensor in $E^\times\otimes D$ whose
cocharacter evaluation is $y_E$. For each $\chi\in X$,
`TorusNorm.rationalCharacter` gives $\chi(y_E)\in E^\times$. The
character need only be defined over $E$.

* Contracting $a$ with $\langle\chi,-\rangle$ gives $\chi(y_E)$.
* For any finite set $W$ of finite places of $E$, the corresponding
  coordinate of the principal idèle tensor is the diagonal image of
  $\chi(y_E)$ at $W$ and all archimedean places of $E$.
* Let $V$ be a finite set of finite places of $F$. Then `outsideValues`
  of this principal tensor is zero exactly when every $\chi(y_E)$ is
  a valuation unit at every finite place of $E$ above a place outside
  $V$ that does not split completely in $E$. Here the valuation is
  multiplicative, so the unit condition has right hand side $1$.

The first two assertions come from the power formula for the lattice
pairing and the diagonal embedding of $E^\times$. The last uses that
the pairings with all characters separate cocharacters. It identifies
the valuation test in the tensor formulation and makes no assertion
about the choice of a global torus.
