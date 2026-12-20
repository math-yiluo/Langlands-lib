# Künneth expansions by proper base change

`cupKunneth` proves `CupKunnethStatement`. The construction gives a
single homogeneous family on the proper scheme $X$ that works after
base change to every allowed second factor. This implements the
Künneth input for the cohomological action in Ngô, *Le lemme fondamental
pour les algèbres de Lie*, §§7.4–7.5. The sections below follow the
Lean file.

## The generators on $X$

Write $A$ and $B$ for the constant units at the point and on $X$, and
$F\dashv G$ for pullback and direct image along the structure map of
$X$, with $e:FA\simeq B$ the inverse of the unit comparison of $F$.
`nonempty_shiftDecomposition_point` splits $GB$ into finitely many
summands $P_j=A[n_j]$ with inclusions $s_j:P_j\to GB$ and projections
$r_j:GB\to P_j$, satisfying $\sum_j r_js_j=1$, $s_jr_j=1$ and
$s_jr_k=0$ for $j\neq k$. Put $d_j=-n_j$; the inverse shift gives an
isomorphism $a_j:A\simeq P_j[d_j]$. The class $b_j$ of degree $d_j$ is
the `generator` of $a_j$ and of the adjoint
$\widetilde s_j:FP_j\to B$ of $s_j$:

$$
B \simeq F A \xrightarrow{F a_j} F(P_j[d_j])
  \simeq (F P_j)[d_j] \xrightarrow{\widetilde s_j[d_j]} B[d_j].
$$

By `shiftedGenerators` these classes give unique expansions
$\sum_j b_j\,F(y_j)$ with coefficients $y_j$ on the right in the shifted
endomorphism ring of $A$.

## Scalars at the point

`bijective_degreeZero` shows that if all shifted endomorphisms of
nonzero degree of an object vanish, the inclusion of its degree-zero
endomorphisms into its shifted endomorphism ring is bijective. At a
separably closed point the nonzero degrees vanish by
`subsingleton_hom_shift_unit_point`, and the scalar map from
$\overline{\mathbf Q}_\ell$ to the endomorphisms of the unit is bijective
by `bijective_padicAlgClUnitEndRingHom_point`. Thus `point_bijective`
identifies the entire shifted endomorphism ring of the unit at the point
with $\overline{\mathbf Q}_\ell$. Since `cupScalar` is pullback of this
identification, `changeCoefficients` (precomposing a bijective expansion
map with a bijection in each coordinate) turns the expansion of the
previous section into the scalar expansion
$c\mapsto\sum_j b_j\,\sigma_X(c_j)$ on $X$.

## Base change in a square of adjunctions

The section `Square` works with a square of shift-compatible functors
$U:C\to C'$, $V:D\to D'$, $F:C\to D$, $F':C'\to D'$ and an isomorphism
$\beta:F'U\simeq VF$ commuting with shifts, together with isomorphisms
$e:FA\simeq B$, $e':F'A'\simeq B'$, $f:UA\simeq A'$, $g:VB\simeq B'$
compatible with $\beta$ (hypothesis `hu`).

- `pullShiftIso` transports $a:A\simeq P[d]$ to $A'\simeq (UP)[d]$.
- `pull_generator`: applying $V$ to a generator of $a$ and $t:FP\to B$
  and conjugating by $g$ gives the generator of the transported
  isomorphism and of $\beta_P$ followed by $V(t)$ and $g$. The proof
  uses the compatibility of $\beta$ with shifts and the hypothesis on
  units.
- `baseChange`: assume that the exchange morphism
  $UG\to G'V$ of $\beta$ is an isomorphism. Transport the splitting of
  $GB$ first by $U$, then by this exchange isomorphism and $G'(g)$, to a
  splitting of $G'B'$. Additivity of $U$ preserves
  $\sum_j r_js_j=1$, and functoriality preserves the other two
  identities. The adjunction identity
  `Adjunction.homEquiv_symm_map_homEquiv_comp_exchangeRight_app` computes
  the adjoints of the transported inclusions, so by `pull_generator`
  and `map_incl` the transported generators are the images of the
  $b_j$ under $V$. Applying `shiftedGenerators` to the transported
  splitting gives bijectivity of
  $(y_j)_j\mapsto\sum_j V(b_j)\,F'(y_j)$.

## The geometric square

For a pullback square with $p:Z\to X$ and $q:Z\to Y$ over the point,
take $U$ and $V$ to be pullback along the structure map of $Y$ and
along $p$, $F'$ pullback along $q$, and $\beta$ the comparison of
composite pullbacks around the square. `unit_square` checks the unit
hypothesis by coherence of the composite pullbacks with the units
(`unit_eq` handles the equality of the two composites to the point).
`exchange` applies proper base change to the proper map $X\to\operatorname{Spec}K$:
the exchange morphism is the base change morphism, which is an
isomorphism. `pull_expansion` then applies `baseChange` and obtains
bijectivity of $(y_j)_j\mapsto\sum_j p^*(b_j)\,q^*(y_j)$ on
`cupRing ℓ Y`, preserving the order of the factors throughout.

`cupKunneth` assembles the two parts from one choice of the
decomposition of $GB$, so the same family $(b_j)$ serves both
conclusions of the statement.
