# Compact charts in the standard-module diagram

The family in AGIKMS, Theorem 6.5.1, pp. 115–117, involves unramified
twists on fixed Levi subgroups. This construction uses restriction to
a compact subgroup for the coordinates of those families.

## One parabolic

Fix a compact open subgroup $K$ of $G$. A `MainDiagram.Series S K` gives
a parabolic $P=MN$ with $G=PK$, a smooth representation $A$ of $M$
and a family $\chi_s$ of unramified characters indexed by $s\in S$.
The characters are taken in `Plancherel.unramifiedCharacters` for a
finite family of continuous positive characters of $M$. The parabolic
and its radical are closed and the Levi projection is continuous.
`induced s` inflates $A\otimes\chi_s$ to $P$ and uses the positive half
modulus of the parabolic for normalized induction.

`picture s` uses `Plancherel.unramifiedNormalizedInductionCompactEquiv`
to identify the sections restricted to $K$ with the fixed compact model.
`chart s t` restricts at $s$ and extends at $t$. This map is the identity
for $s=t$, preserves values on $K$, and intertwines right translation by
$K$. For the full exponent space `frame` supplies these coordinates
based at its origin for `Mixed.Frame`.

## Two columns

Each `CompactColumn` specifies the reordering, the surjection to the
maximal induction and its inclusion into the opposite ordering. The
inclusion is required to act on values over $K$ by a single linear map
$j$ independent of the parameter. The intended $j$ is the inducing
embedding followed by evaluation at the inner identity as in Step 3.

`Series.chart_map` verifies that a family of maps $J_s$ satisfying this
condition commutes with the changes of chart. Indeed, on $K$ both orders
give $k\mapsto j(f(k))$, and restriction at the target is injective.
This argument allows the source and target parabolics to differ.

`CompactDiagram` takes two such columns with common $K$ and the sorted
and maximal horizontal maps. `fiber` records their induced modules and
arrows. In `charts` the sorted and maximal source coordinates go from
zero to $s$, and both output coordinates go from $s$ to zero.
`intermediate` supplies the additional charts, their equivariance, and
the two identities for the inclusions in `Charts.Intermediate`. The
identity on the right uses `chart_map` in the reverse parameter order.

This constructs the charts from the specified parabolics, factorizations
and operators. It does not establish an Iwasawa decomposition, identify
the given maps with normalized intertwining integrals, or assert
regularity of their coefficients.
