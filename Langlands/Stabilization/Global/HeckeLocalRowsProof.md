# Standard character data for the local orbit rows: proof

`Langlands.Stabilization.Global.heckeLocalRows` proves
[`HeckeLocalRowsStatement`](HeckeLocalRows.md), the comparison between the
rows of the local expansion in `HeckeLocal` and the standard character data
of `OrbitProducts` (Arthur, *The Endoscopic Classification of
Representations*, §3.5). Of the four premises, the first clause of
`OrbitProductsStatement` is used for triangularity, and
`StandardTraceInterpolationStatement`, applied to the finite rank separation
and local trace interpolation premises, is used for interpolation. Everything
else is a change of labels along a presentation.

Fix a local family $A$, an expansion $P$ of it and rows $R$ of $P$.

## Interpolation

`Rows.interpolates_of_standardModels`. Let $m$ be a Levi coordinate, $T$ a
finite set of orbits of $R$ at $m$ and $c$ a function on $T$. `StandardModels`
gives an ordinary test space $U$ and standard traces
$B$ on $U$, indexed by $T$, which realize the lifted traces
`R.basis m o` for $o\in T$ on averaged tests. The last clause of
`StandardTraceInterpolationStatement` for $B$, with test space `A.Q m`, the
family $o\mapsto$ `R.basis m o` and the values $c$, gives a test
$f\in$ `A.Q m` whose lifted traces are the prescribed values. This is
`R.Interpolates`.

## Transport along a presentation

Now let $M$ be standard character data on the index set of $P$ and $D$ a
presentation of $R$ by $M$, with orbit bijection `D.orbit` and occurrence
bijection `D.triple`. Four elementary facts are used throughout.

- `orbit_triple`: for an occurrence $j$, the orbit of the triple
  `D.triple j` in $M$ is `D.orbit` of the orbit of $j$ in $R$. This is
  `D.label` read backwards.
- `orbit_leading`: `D.orbit (R.leading l) = M.leading l`. Indeed
  `R.leading l` is the orbit of `R.head l`; `D.label` turns its image into
  the orbit of `D.triple (R.head l)`, which is `M.first l` by `D.head`, and
  the orbit of `M.first l` is `M.leading l` by definition. This is the second
  conclusion.
- `triple_mem_terms`: if $j$ lies in `R.terms l`, then `D.triple j` lies in
  `M.terms l`, because `D.terms` identifies `M.terms l` with the image of
  `R.terms l` under `D.triple`.
- `coeff_ne_zero`: for such $j$, `D.coeff` gives
  `R.n l j = M.coeff l (D.triple j)`, so a nonzero coefficient in $R$ is a
  nonzero coefficient in $M$.

**Triangularity** (`triangular`). The first clause of
`OrbitProductsStatement` at $M$ gives `M.Triangular`. Let $j$ lie in
`R.terms l` with `R.n l j ≠ 0`, and let $b$ be `D.triple j`. Then $b$ lies in
`M.terms l` with nonzero coefficient, so the triangularity of $M$ applies to
$b$. By `D.norm` and `D.dim`, the norm and dimension of an orbit of $R$ are
the orbit norm and orbit dimension of its image under `D.orbit`. By
`orbit_triple` and `orbit_leading`, the images of the orbit of $j$ and of
`R.leading l` are the orbit of $b$ and `M.leading l`, and by `D.coeff` the
positivity of `R.n l j` is that of `M.coeff l b`. After these rewritings the
condition for $b$ in $M$ is the condition for $j$ in $R$.

**Orbit entries** (`entry_eq`). Both entries are sums over term lists.
Rewrite `M.terms l` as the image of `R.terms l` under `D.triple` and use
`Finset.sum_image`, which applies because `D.triple` is injective. Termwise,
for $j$ in `R.terms l`, the orbit of `D.triple j` equals `D.orbit o` exactly
when the orbit of $j$ equals $o$, by `orbit_triple` and injectivity of
`D.orbit`. When both conditions hold, the summands agree by `D.coeff` and
`D.gamma`; otherwise both are zero.

**Finite blocks** (`finiteBlocks`). Let `M.FiniteClasses` be witnessed by a
class map $q$ on the orbits of $M$ with finite fibres. Given an orbit $o$ of
$R$, take for $B$ the set of orbits $t$ of $R$ with
$q(D(t))=q(D(o))$, where $D$ stands for `D.orbit`. It is the preimage under
the injective map `D.orbit` of a finite fibre of $q$, hence finite
(`Set.Finite.preimage`), and it contains $o$. Let $j$ lie in `R.terms l` with
`R.n l j ≠ 0` and with orbit in $B$. The class condition at
`D.triple j`, which lies in `M.terms l` with nonzero coefficient, gives
$q(D(\text{orbit of } j))=q(\texttt{M.leading l})$ by `orbit_triple`. By
`orbit_leading`, `M.leading l` is `D.orbit (R.leading l)`, so `R.leading l`
has the class of $o$ and lies in $B$.

**Character expansion** (`expands`). Let $X$ be a compatible family. The
character of the index $l$ at $X$ is by definition the trace of the action
of $X$ at the coordinate of $l$, so `D.Formula` at $l$ and the tuple of tests
of $X$ expresses it as a sum over `M.terms l`. Rewrite this as a sum over
`R.terms l` with `Finset.sum_image`. For an occurrence $j$, the occurrence
`D.triple.symm (D.triple j)` in the summand is $j$
(`Equiv.symm_apply_apply`), so the last factor is `R.trace j X`. The product
of the integral coefficient and the Fourier pairing of `D.triple j` is
`M.coeff l (D.triple j)` by definition, which is `R.n l j` by `D.coeff`, and
the gamma factor is `R.γ j` by `D.gamma`. The result is `R.Expands`.

## Assembly

`heckeLocalRows` takes the four premises and the rows $R$, proves the
interpolation clause with `Rows.interpolates_of_standardModels`, and for a
presentation $D$ combines `triangular` (with the first clause of
`OrbitProductsStatement` at $M$), `orbit_leading`, `entry_eq`,
`finiteBlocks` and `expands`. The theorem has the universe parameters of the
statement in the same order.

## Declarations

In the namespace `Langlands.Stabilization.Global`:

- `heckeLocalRows`;
- `LocalFamily.Expansion.Rows.interpolates_of_standardModels`;
- in `LocalFamily.Expansion.Rows.Presentation`: `orbit_triple`,
  `orbit_leading`, `triple_mem_terms`, `coeff_ne_zero`, `triangular`,
  `entry_eq`, `finiteBlocks`, `expands`.

## Dependencies

- `Langlands.Stabilization.Global.HeckeLocalRows` (the statement,
  `StandardModels`, `Presentation`, `Presentation.Formula`,
  `LocalRows.FiniteClasses`), and through it
  `Langlands.Stabilization.Global.HeckeLocal` (`Rows`, `Rows.Interpolates`,
  `Rows.Triangular`, `Rows.entry`, `Rows.FiniteBlocks`, `Rows.Expands`),
  `Langlands.Stabilization.Global.OrbitProducts` (`LocalRows`,
  `LocalRows.coeff`, `LocalRows.entry`, `LocalRows.Triangular`,
  `OrbitProductsStatement`) and
  `Langlands.Stabilization.Global.StandardTraceInterpolation`
  (`StandardTraces`, `StandardTraceInterpolationStatement`).
- Mathlib: `Finset.sum_image`, `Finset.sum_congr`, `Finset.mem_image_of_mem`,
  `Function.Injective.injOn`, `Set.Finite.preimage`,
  `Set.Finite.mem_toFinset`, `Equiv.symm_apply_apply`, `ite_eq_left`,
  `ite_eq_right`.
