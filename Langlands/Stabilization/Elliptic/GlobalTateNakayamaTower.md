# Cocharacter values on a tower of fields, with algebra coefficients

The module `GlobalTateNakayamaTower` proves one compatibility used when the splitting
field of a torus is enlarged. Let $F\subseteq E\subseteq M$ be fields, $T$ a commutative
group scheme over $F$, and $R$ a commutative ring that is an algebra over $F$, $E$ and $M$
compatibly (scalar towers $F\to E\to R$, $E\to M\to R$, $F\to M\to R$).

`cocharacterValue_towerExtension_algebra` states that for a cocharacter $\nu$ of $T_E$
and a unit $a\in R^\times$,

$$
\mathrm{cocharacterValue}_{F,M}(\mathrm{towerExtension}(\nu))(a)=
\mathrm{cocharacterValue}_{F,E}(\nu)(a)
$$

in $T(R)$: extending $\nu$ from $T_E$ to $T_M$ (`towerExtension`, the base change along
$E\to M$ followed by the tower isomorphism $(T_E)_M\cong T_M$) does not change its value
at a unit of an $M$-algebra.

## Proof

`towerExtension F E M T ν` is by definition the base change `cocharacterLattice.baseChange`
of $\nu$ along $E\to M$, transported by `cocharacterLattice.congr` along the inverse of the
tower isomorphism `towerIsoOf`. The proof follows these two steps.

- `groupTowerIsoOf_inv_fst_algebra`, `cocharacterValue_left_algebra`,
  `groupHom_congr_towerIso_symm_algebra` and `cocharacterValue_towerIso_algebra`: the value
  of a cocharacter of $T_M$ transported along the tower isomorphism is the image, under the
  base-change identification `Lie.affineBaseChangeEquiv` of $R$-points of $T_E$ with
  $R$-points of $T$, of the value of the corresponding cocharacter of $(T_E)_M$.
- `cocharacterValue_baseChange_algebra`: the value at $a$ of the base change of $\nu$ to
  $M$ is the $R$-point of $\mathbb G_m$ given by $a$ (over $E$) composed with $\nu$; this
  uses the naturality of `Gm.pointsEquiv` and `cocharacterLattice.baseChange_points`.

`cocharacterValue_apply_algebra` unfolds the value over $E$ to the same expression, which
closes the computation.
