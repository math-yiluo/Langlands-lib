# Changing local normalizations in adelic transfer: proof

`Langlands.Stabilization.Global.heckeNormalization` proves
[`HeckeNormalizationStatement`](HeckeNormalization.md). Fix a number field
$F$ and units $e_v\in\mathbb C^\times$, one for each place $v$, with
`HasFiniteProduct e 1`: only finitely many $e_v$ differ from $1$ and
$\prod_v e_v=1$ as a finite product (`finprod`). Write $c_i$ for
`scalar e i`, the scalar of a block $i$: the product of $e_v$ over the
infinite places for the joint infinite block `none`, and $e_v$ for the
finite block `some v`. The proof uses no property of the orbital families,
of the test maps or of the spectral data beyond their definitions.

## A finite set containing the support

`exists_contains`. The places $p$ with $e_{\mathrm{inr}\,p}\ne1$ form the
preimage of the multiplicative support of $e$ under the injection
`Sum.inr` of finite places into places. This preimage is finite
(`Set.Finite.preimage`), and its `toFinset` satisfies `Contains e`.
`contains_mono` records that `Contains e V` passes to every
$W\supseteq V$.

## The block scalars at a level

Let $V$ be a finite set of finite places with `Contains e V`.

- `blocks_places`: `blocks (places V)` is `Finset.insertNone V`, the
  joint infinite block together with the finite places of $V$ (checked
  membershipwise with `none_mem_blocks` and `some_mem_blocks`).
- `prod_blocks`: by `Finset.prod_insertNone` and `Finset.prod_disjSum`,
  the product of $c_i$ over these blocks is the product of $e_u$ over
  `places V`, the disjoint sum of all infinite places and $V$. This holds
  by definition of `scalar` once both products are split.
- `prod_scalar`: the multiplicative support of $e$ lies in `places V`
  (an infinite place always does; a finite place $p\notin V$ has
  $e_p=1$). Hence `finprod_eq_prod_of_mulSupport_subset` identifies the
  product over `places V` with $\prod_v e_v=1$. This is the first part of
  the second conjunct.
- `scalar_eq_one`: every block outside `blocks (places V)` is `some p`
  with $p\notin V$, so its scalar is one.
- `prod_scalar_of_subset`: for a finite set $S$ of blocks containing
  `blocks (places V)`, `Finset.prod_subset` and `scalar_eq_one` give
  $\prod_{i\in S}c_i=1$ as well.

## The rescaled rows

Fix orbital families $A$, $B$ over the blocks and `R : MatchingFamily A B`.

- `row_rows`, `row_rows_apply`: the row of `rows e R` at $i$ and a regular
  index $j$ is `Finsupp.linearCombination` of the orbital forms applied to
  $c_i$ times the coefficient vector, hence by linearity (`map_smul`) it is
  $c_i$ times the row of $R$. The regular indices of `rows e R` are those of
  $R$ by definition.
- `productFunctional_smul`: for linear forms $\ell_i$ on finitely many
  factors and scalars $a_i$, the product functional of $(a_i\ell_i)$ is
  $(\prod_i a_i)$ times that of $(\ell_i)$. Both sides are linear on the
  tensor product, so by `PiTensorProduct.ext` it suffices to compare them on
  pure tensors, where `productFunctional_tprod` and
  `Finset.prod_mul_distrib` apply.
- `matchesAt_rows`: if $\prod_{i\in S}c_i=1$ then
  `(rows e R).MatchesAt S x y ↔ R.MatchesAt S x y` for all `x`, `y`. For
  each choice $j$ of regular indices, the right side of the equation in
  `MatchesAt` is the product functional of the rows at $j$. By the two
  preceding facts it is multiplied by $\prod_{i\in S}c_i$, which is one
  (after `Finset.prod_coe_sort` and `Units.coe_prod`). The left side does
  not involve the rows.

Applied with $S=$ `blocks (places V)` and `prod_scalar`, `matchesAt_rows`
gives `SameAt e R V`.

## Transfer inputs

- `existsMatches_rows`: `ExistsMatches` holds for the row of `rows e R` at
  $i$ if and only if it holds for that of $R$. If $g$ matches $f$ for the
  rescaled row, then $c_i^{-1}g$ matches $f$ for the original row, since the
  orbital forms are linear and $c_i\neq0$ (`inv_mul_cancel_left₀`).
  Conversely, if $g$ matches $f$ for the original row, then $c_ig$ matches
  $f$ for the rescaled row.
- `Determines` only involves the regular indices and the orbital forms of
  $B$, which are the same for both families, so the two conditions coincide
  by definition.
- `matchesLocal_rows`: where $c_i=1$ the rescaled row equals the original
  one, so `MatchesLocal` is unchanged.
- `inputs_rows`: if $c_i=1$ for every block $i\notin E$, then
  `(rows e R).Inputs E ↔ R.Inputs E`, by the three points above, the unit
  condition being only required outside $E$.

With $E=$ `blocks (places V)` and `scalar_eq_one`, this is the equivalence
of the two `Inputs` conditions in the statement.

## Restricted tensor matches

`matches_rows`. A match `Matches f g` at the exceptional set
`blocks (places V)` is witnessed at a stage $W$ containing
`blocks (places V)`, by a source tensor $x$ at $W$ including to $f$, a
target tensor $y$ with `MatchesAt W x y`, and the equivalence of $g$ with
the inclusion of $y$. Only the middle condition involves the rows. By
`prod_scalar_of_subset` the block scalars have product one on $W$, and
`matchesAt_rows` shows that this condition is the same for `rows e R` and
$R$. This completes the second conjunct.

## Transfer tests

Let `M : TransferTests D K S H` with `Contains e M.bad`.

- `Valid e M`: its field `inputs` is `inputs_rows` applied to `M.inputs`
  with `scalar_eq_one` for `M.bad`. For its field `matchesAt`, every level
  $V\supseteq$ `M.bad` satisfies `Contains e V` (`contains_mono`), so
  `prod_scalar` and `matchesAt_rows` give `SameAt e M.rows V`.
- `IsMatch`: `change e M h` has the same bad set, orbital families, test
  maps and spectrum as $M$. In `TransferTests.IsMatch` only the condition
  `MatchesAt (blocks (places V)) x y` involves the rows, and the field
  `matchesAt` of `Valid` makes it the same for both. So the two predicates
  agree at every level $V$ and all tests $f$, $g$, with the same witnesses
  of the stage.
- `transfer`: by function and propositional extensionality the two
  predicates `IsMatch` are equal. `TransferTests.transfer a f` is, by
  definition, the value at `IsMatch` of a single function of a predicate
  $P$: if some $V$ and $g$ satisfy $P\,V\,f\,g$, the ordered spectral sum at
  the chosen $V$ and $g$, and $0$ otherwise. The dependent choices only
  enter through this function, so `congrArg` applied to the equality of the
  predicates gives the equality of the two transfers for every coefficient
  family $a$ and test $f$.

## Declarations

Public: `Langlands.Stabilization.Global.heckeNormalization`.

Private, in the namespace `Langlands.Stabilization.Global.HeckeNormalization`:
`productFunctional_smul`, `blocks_places`, `prod_blocks`,
`exists_contains`, `contains_mono`, `scalar_eq_one`, `prod_scalar`,
`prod_scalar_of_subset`, `row_rows`, `row_rows_apply`, `matchesAt_rows`,
`existsMatches_rows`, `matchesLocal_rows`, `inputs_rows`, `matches_rows`.

## Dependencies

- `Langlands.Stabilization.Global.HeckeNormalization` (the statement, with
  `scalar`, `Contains`, `rows`, `SameAt`, `Valid` and `change`). Through
  its imports it supplies `Langlands.Endoscopy.Global.MatchingTensor`
  (`MatchingFamily`, `MatchesLocal`, `MatchesAt`, `Matches`, `Inputs`),
  `Langlands.Endoscopy.Global.PlaceTests` (`Block`, `blocks`,
  `none_mem_blocks`, `some_mem_blocks`),
  `Langlands.Stabilization.Spectral.AdelicStability` (`places`),
  `Langlands.Stabilization.Spectral.AdelicTransferTrace` (`TransferTests`,
  `IsMatch`, `transfer`), `Langlands.Endoscopy.SimultaneousTransfer`
  (`Matching.row`, `ExistsMatches`, `Determines`),
  `Langlands.Representation.Tensor.ProductFunctionals`
  (`productFunctional`, `productFunctional_tprod`) and
  `Langlands.Endoscopy.TransferFactor.RootProductStatement`
  (`HasFiniteProduct`).
- Mathlib: `finprod_eq_prod_of_mulSupport_subset`, `Finset.prod_disjSum`,
  `Finset.prod_insertNone`, `Finset.prod_subset`, `Finset.prod_coe_sort`,
  `Finset.prod_mul_distrib`, `Units.coe_prod`, `Set.Finite.preimage`,
  `PiTensorProduct.ext`, `map_smul`, `inv_mul_cancel_left₀`.
