# Adelic enlargement of realized transfer tensors

`RealizedLevels.enlargement` proves `RealizedLevels.EnlargementStatement`
for a number field, a global K-group, a central torus with character and
transfer levels. The proof compares the normalization of the units in
`RealizedUnits` with the adelic extension in `TraceFormula.Ordinary.Extension`.
It works on the underlying functions, without requiring that the tensors
have lifts to norm-one Hecke tests.

Fix a component and a matching central datum `A`. Write $V=L.V$,
$W=M.V$ and $S=W\setminus V$. Assume $V\subseteq W$, all infinite places
are in $V$, the places of $S$ are good, and `OutsideFits` holds for both
levels. Write $x_S$ for the coordinates of an adelic point $x$ on the
component at $S$, $u_S$ for the product of the local unit tests there,
and $U_L(x)$ for `awayUnit` evaluated on the part of $x$ outside $V$.

## The outside factors

`units_mul_outside` proves the following identity on all adelic points
of the component.

$$
u_S(x_S)U_M(x)=U_L(x).
$$

By `OutsideFits`, a nonzero $U_L(x)$ gives a central element $z$ trivial
on $V$ with $x_p z_p^{-1}$ in the local compact subgroup at every finite
place outside $V$. Conversely any such $z$ gives
$U_L(x)=A.\zeta(z)^{-1}$ by `awayUnit_mul`. The same argument applies
to $M$.

* Suppose the left side vanishes and the right side is nonzero. Project
  its central element $z$ away from $W$. This projection is still central
  by `M.split` and gives a nonzero value for $U_M(x)$. By `Matches.image`
  and `GlobalCentralTorus.restrict_mem_range`, the restriction of $z$ to
  $S$ comes from a tuple on the local tori (`Matches.localPoints_mem_range`).
  Thus `RealizedTests.units_value` gives a nonzero inverse character value
  for $u_S(x_S)$ as well, a contradiction.
* If the left side is nonzero, `PlaceTests.unit_spec` supplies local
  central multipliers bringing each new coordinate into the compact
  subgroup. Use their inverses to write $x_S=k\,\mathrm{embed}(t)$.
  The value of $u_S$ is $\zeta_S(t)^{-1}$ by `RealizedTests.units_value`.
  Insert $t$ with identity coordinates outside $S$ and embed it in the
  adelic component. `Matches.insert_localPoints` gives this element of
  `A.Z` with character $\zeta_S(t)$. Indeed, the embeddings commute with
  localization by `centralHeight`, and `character_ofPlaces` compares the
  characters by evaluating both homomorphisms on tuples supported at one
  place and applying `MonoidHom.pi_ext`. Now multiply the inserted element
  by the central factor for $U_M(x)$. Their supports are disjoint, so the
  product corrects the coordinates at every place outside $V$. Its inverse
  character is precisely the left side.

## Height and tensor evaluation

`extend_level_apply` expresses the extended realization at $x$ in the
adelic height domain as the evaluation on $x_V$ times $U_L(x)$. When
$U_L(x)$ vanishes, this follows directly from `CentralFibre.extend_apply`.
Otherwise the away part belongs to the product of the outside compact
subgroup and the outside centre. The first has trivial height and the
second has height in the central image. Hence `fst_mem_heightSubgroup`
puts $x_V$ in `localDomain`, where extension by zero preserves the value.
The insertion `ofPlaces` recovers every coordinate in $V$ by
`atPlace_ofPlaces`, including the entire joint archimedean tuple.

Apply this formula at both levels. `RealizedTests.LocalLabels.points_transition`
expresses evaluation of the enlarged tensor at $x_W$ as evaluation of the
old tensor at $x_V$ times $u_S(x_S)$. This identity already includes the
passage from elementary tensors to all tensors by linearity. Multiplication
by $U_M(x)$ and the outside factor identity give the asserted equality of
adelic functions.
