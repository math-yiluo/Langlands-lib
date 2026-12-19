# Regular data from transfer diagrams and unit integrals: proof

`Langlands.Endoscopy.Weighted.Unramified.inducedRegular` proves
`InducedRegularStatement` from [InducedRegular](InducedRegular.md), the
conjunction of `DiagramRowStatement`, `RegularAverageStatement` and
`InducedComparisonStatement`. Besides the definitions it uses four results
proved in other modules:

* `centralSum` (`CentralSumStatement`) of
  [EquisingularComparisonProof](EquisingularComparisonProof.md): over
  finitely many disjoint central cosets that resolve a distribution, the
  auxiliary average is the finite sum of the character-weighted ordinary
  terms;
* `unitEvaluation` (`UnitEvaluationStatement`) of
  [UnitEvaluationProof](UnitEvaluationProof.md), through its third conjunct
  `UnitSpanStatement`: on the complex span of regular integral
  presentations, the ordinary value of the distribution coordinate is the
  scalar coordinate;
* `movingOrder` (`MovingOrderStatement`) of
  [RootBoundsProof](RootBoundsProof.md): under `ExponentialBound`, a finite
  order integral matrix of size at most the dimension parameter has positive
  order prime to the residue characteristic;
* `regularBridge` (`RegularBridgeStatement`) of
  [RegularComparisonProof](RegularComparisonProof.md): for a family of
  `RegularData`, the endoscopic and transferred forms at each regular
  evaluation are the corresponding scalar sums.

## The row in Levi coordinates

Let $L$ be a `LeviMatching` for $R$ and $M$, with inclusion
$\iota : X_M \to X$, source points $p$, target points $q$ and coefficient
presentation $U$ (an `UnramifiedCoefficient`).

* `LeviMatching.rows_coeff_apply`: the restricted coefficient at a row $j$
  and an orbital index $i$ is $U.\mathrm{value}(q_j, p_i)$, by the field
  `value` of the full matching.
* `LeviMatching.rows_isTransfer`: `rows` has the same row functionals as
  `allRows` at the ambient-regular indices, so the field `transfer` gives
  `L.rows.IsTransfer L.T`.
* `LeviMatching.map_centralizer`: for $x\in X_M$ the image under
  $M\hookrightarrow G$ of the centralizer of $x$ in $M$ is
  $M\cap Z_G(\iota x)$. For $m\in M$, $m$ fixes $x$ if and only if it fixes
  $\iota x$: the field `conj` makes $\iota$ equivariant and the field
  `injective` makes it injective.
* `LeviMatching.relIndex_map_neutral`: hence the relative index of the
  image of the neutral subgroup $H_x=U.\mathrm{neutral}(\operatorname{ad} x)$
  in $M\cap Z_G(\iota x)$ equals the relative index of $H_x$ in the
  centralizer of $x$ in $M$, by `Subgroup.relIndex_map_map_of_injective`
  for the injective inclusion of $M$.

`diagramRow` proves `DiagramRowStatement`. Its first conjunct is
`rows_isTransfer`. Fix a row $j$, summands $S$ with representatives
$\delta_r$, and $i : I\to$ orbital indices with `L.Presents j S i`. The
latter gives $\delta_r=\iota(p_{i(r)})$, the connected subgroup of $r$ as the
image of $H_{p_{i(r)}}$, a diagram $k_r$ at $(q_j,p_{i(r)})$, and the factor
$\Delta_r$ as the adjoint factor at $k_r$ times the ratio of the two
character lifts. It also says that every diagram at $(q_j, p_{i'})$ puts
$\iota(p_{i'})$ in the matching locus.

* Injectivity: if $i(r)=i(r')$ then $\delta_r=\delta_{r'}$, so $\delta_r$
  and $\delta_{r'}$ are conjugate by $1\in M$ and the field `separates` of
  `S.reps` gives $r=r'$.
* Support: by `UnramifiedCoefficient.value_ne_zero_iff` the coefficient at
  $i'$ is nonzero exactly when a diagram exists at $(q_j,p_{i'})$. The
  diagram $k_r$ shows that each $i(r)$ is in the support. Conversely a
  diagram at $(q_j,p_{i'})$ puts $\iota(p_{i'})$ in the locus. By the field
  `covers` of `S.reps` it is $M$-conjugate to some $\delta_r=\iota(p_{i(r)})$,
  and the field `separates` of $L$ gives $i(r)=i'$.
* The row: compare coefficients at every orbital index $i'$. The sum
  `leviRow` is evaluated with `Finsupp.finsetSum_apply`. If $i'=i(r)$,
  injectivity leaves only the term of $r$. The field `formula` of $U$ at the
  diagram $k_r$, the scale $\sqrt d$ and `relIndex_map_neutral` show that
  both sides equal
  $\sqrt d\,\Delta_r/[M\cap Z_G(\delta_r):\iota(H_{p_{i(r)}})]$.
  If $i'$ is not in the range of $i$, both sides vanish: the coefficient by
  the support description, each term of the sum since its index differs
  from $i'$.

## Finite reduction of the auxiliary average

For an `Auxiliary` $D$ with compact open subgroup $K$ of $C$:

* `Auxiliary.mem_cell_iff`: $z$ lies in the coset `D.cell x` if and only if
  $x$ and $z$ have the same image in $C/K$ (`QuotientGroup.eq`).
  `Auxiliary.isOpen_cell` and `Auxiliary.mem_cell_self` record that cosets
  are open and contain their representative.
* `Auxiliary.exists_disjointCells_cover`: a compact $s\subseteq C$ lies in
  the union of finitely many pairwise disjoint cosets. The cosets
  `D.cell z`, $z\in s$, are an open cover of $s$, so finitely many,
  indexed by a finite set $T$, suffice (`IsCompact.elim_finite_subcover`).
  Replace each $x\in T$ by the chosen representative $\rho(x)$ of its class
  in $C/K$ (`Quotient.out`, with `QuotientGroup.out_eq'`). The cosets of
  $\rho(x)$ and $x$ coincide. Distinct elements of $\rho(T)$ have distinct
  classes, so their cosets are disjoint.

`regularAverage_of_unitSpan` proves `RegularAverageStatement` from
`UnitSpanStatement`. Let $z$ be presented by the function $f$ of
`Auxiliary.RegularAverage`, with its `OrbitalTopology`. The latter supplies
the topological hypotheses of `UnitSpanStatement`. At each $c\in C$, that
statement applied to the pair
$(\operatorname{atCenter}(c)(\operatorname{ev}_j), f(c))$ in the span gives
$r(\operatorname{atCenter}(c)(\operatorname{ev}_j))=f(c)$. Cover the compact
support of $f$ by finitely many disjoint cosets $P$ as above. These cosets
resolve $\operatorname{ev}_j$. On the coset of $x$ every $y$ is $x(x^{-1}y)$
with $x^{-1}y\in K$, so $f(y)=f(x)$ by invariance of $f$ under $K$. Off the
cosets, $y$ is outside the topological support, so $f(y)=0$. Finally
$z=\int_C\chi(c)^{-1}f(c)\,dc$ is the average `D.average` at
$\operatorname{ev}_j$, and `centralSum` turns it into the asserted finite
sum.

## The comparison

`InducedRegular.comparison` constructs `Comparison` for an induced datum
$P$ over $F$ of characteristic zero from `UnitSpanStatement` and
`MovingOrderStatement`. The regular identity of the scalar sums is not
used.

* `pos` and `unit`: `MovingOrderStatement` at the fields `bound`, `size`
  and `finiteOrder`.
* `transfer` and `row`: `diagramRow` for $P.L$, at the summands, indices
  and diagrams of each row, with $d$ the normalized absolute value of
  $\det(1-\theta)$; the field `scale` is the hypothesis on $\sqrt d$.
* `integral`: `UnitSpanStatement` for $P.R$ with the topology `P.top`. The
  field `integrals` is a single regular integral presentation, hence in the
  span.
* `reduce`: `regularAverage_of_unitSpan` at the field `averages`.

`inducedComparison_of` proves `InducedComparisonStatement` from these
inputs and `RegularBridgeStatement`. The comparisons are
`InducedRegular.comparison`. The first conjunct of `RegularBridgeStatement`
for the family `toRegular` gives the two evaluations, since `toRegular`
keeps the rows and the scalar sums. The equivalence holds by definition:
`RegularData.OnRegular` of this family is the same `RegularSupportIdentity`.

`inducedRegular_of_unitEvaluation` combines `diagramRow`,
`regularAverage_of_unitSpan` and `inducedComparison_of`, given
`UnitEvaluationStatement`, with `movingOrder` and `regularBridge`. Finally
`inducedRegular` applies it to `unitEvaluation`.

The page of the statement, [InducedRegular](InducedRegular.md), describes
its mathematical content and sources.
