# The two lattices of a framed cameral fibre

`Langlands.Ngo.cameralLattice` proves [`CameralLatticeStatement`](CameralLattice.md).
Let $J$ be a given `ToralTwist.CameralTorus` over $B$ for a root datum with
finite root set and finite free lattices $X,Y$. Fix a field point
$b\colon\operatorname{Spec} K\to B$, an outer frame $s$ and a cameral lift
$x$ there. Write $T=J_K$ for the base change. The theorem gives a
`J.LatticeChart b s x`, identifying both integral lattices of $T$.

This is the lattice calculation for the pointed twist in Ngô Bảo Châu,
*Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS 111
(2010), p. 13, (1.4.2) and §1.4.4. The calculation starts with the
evaluation maps of the given torus. Construction of the torus from the
cameral cover is a separate question.

## Evaluation on all tests

For a $K$-scheme $U$, `baseChangePointsEquiv` views $y\in T(U)$ as a
point of $J$ over $B$. Restrict $s,x$ along `projection b U` and apply
`J.eval` to this point. This gives a group isomorphism
$$
 E_U\colon T(U)\longrightarrow
 \operatorname{Hom}(X,\Gamma(U,\mathcal O_U)^\times).
$$
For $m\colon V\to U$ over $K$, the projection from $V$ factors through
that from $U$. Thus `baseChangePointsEquiv_naturality` and
`coordinate_naturality` give $E_V(m^*y)(\chi)=m^*(E_U(y)(\chi))$.
The argument uses global units on arbitrary tests, including nonaffine ones.

## Characters

Choose basis coordinates $d\colon X\simeq\mathbb Z^L$ and put
$\chi_i=d^{-1}(e_i)$. In `character_chart`, `Diagonalizable.charEquiv`
sends $E_U(y)$ to the tuple $(E_U(y)(\chi_i))_{i\in L}$. This is a
natural identification of point groups with the same tuples of units
that describe $\mathbb G_m^L$. Hence `isoOfPointModels` gives an
isomorphism $i\colon T\simeq\mathbb G_m^L$ with this effect on points.

Apply the inverse of `splitTorus.characterLatticeEquiv` to $d(\chi)$
and pull the resulting character back along $i$. This defines a linear
isomorphism $l\colon X\simeq X^*(T)$. By the split character formula and
`isoOfPointModels_hom`, its value is
$$
 l(\chi)(y)=\prod_{j\in L} E_U(y)(\chi_j)^{d(\chi)_j}=E_U(y)(\chi).
$$
The last equality evaluates the inverse law of `Diagonalizable.charEquiv`
at $\chi$. This proves the required `char_eval` for the original frame
and lift.

## Cocharacters

The pairing by composition on $T$ is perfect by
`IsSplitTorus.isPerfPair_latticePairing`. The root datum pairing is also
perfect. The proof `cocharacter_chart` composes the resulting duality
isomorphisms with the dual of $l^{-1}$ to obtain
$$
 Y\simeq X^\vee\xrightarrow{(l^{-1})^\vee}X^*(T)^\vee\simeq X_*(T),
 \qquad \nu\longmapsto q(\nu).
$$
Evaluating the functional for $q(\nu)$ at $l(\chi)$ gives
$\langle l(\chi),q(\nu)\rangle_T=P(\chi,\nu)$, the `pairing` field of
the chart.
