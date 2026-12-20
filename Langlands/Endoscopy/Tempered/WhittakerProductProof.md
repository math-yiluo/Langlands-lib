# Products of absolute Artin factors on a finite direct product

`Langlands.Endoscopy.Tempered.DirectProduct.whittakerProduct` proves
[`WhittakerProductStatement`](WhittakerProductStatement.md) in its universe
`u`. Each clause is a finite product calculation on the supplied block data.
The arguments mirror the factorization of the Kottwitz–Shelstad terms recorded
in the statement's page (KS §4.5, §5.3, (A.3.12)–(A.3.14); KS2 (5.5.2)). The
proof uses only the laws stated in the structures `PairingBlocks`, `RootBlocks`,
`ActionBlocks`, `LieBlocks`, `Epsilon` and
[`TorusComplex.Pairing`](../Principal/TorusComplex.md). The hypothesis
`CharZero F` is not used.

## Cycles and pairings

The general lemmas are in the namespace
`Langlands.Endoscopy.Tempered.DirectProduct.WhittakerProduct`. For a complex
`C : TorusComplex Γ A B`, `isCycle_one` shows that the unit cochain is a cycle
when it is regular. `isCycle_mul` shows that the product of two cycles is a
cycle when the product of two regular cochains is regular. The cocycle and
differential conditions are multiplicative because `A` and `B` are commutative
and the actions are by group automorphisms. `isCycle_prod` extends this to
finite products by `Finset.induction_on`.

For a pairing `P`, the law `mul_right` at `1 * 1` gives
`P.pair x 1 = P.pair x 1 * P.pair x 1`, and cancellation gives
`pair_one_right`, `P.pair x 1 = 1`. Induction on the finite set with
`mul_right` and `isCycle_prod` then gives `pair_prod_right`: on a cycle `x` the
pairing with a finite product of cycles is the product of the pairings. The
fields `one` and `mul` of `PairingBlocks` supply the two regularity
hypotheses on the dual complex.

`PairingBlocks.pair_eq_prod` evaluates the total pairing. Write
`p.dual = (∏ i, (axis i).push (q i).dual) * p.Y.boundary v` using the field
`right`. Each pushed cycle is a cycle by `TorusComplex.Map.cycle`, so their
product is a cycle. The law `change_right` removes the boundary, and
`pair_prod_right` distributes the pairing over the product. For each factor
the field `adjoint` gives

\[
 P(x, j_i y) = Q_i(p_i x, y),
\]

and the field `left` writes `p_i` of the total geometric cycle as the cycle of
the factor times a boundary. The law `change_left` removes this boundary. This
gives `pair(p) = ∏ i, pair(q i)`. Inverting both sides with
`Finset.prod_inv_distrib` gives `PairingBlocks.deltaImp_eq_prod`, the first
clause of the statement.

## Lie factors

`WhittakerProduct.det_blockDiagonal'` computes the determinant of
`Matrix.blockDiagonal' d` for blocks `d i` of varying size, including empty
ones. It chooses a linear order on the finite index type by
`LinearOrder.lift'` along `Fintype.equivFin`. The matrix is block triangular
for `Sigma.fst` by `Matrix.blockTriangular_blockDiagonal'`, and
`Matrix.BlockTriangular.det_fintype` writes its determinant as the product of
the determinants of the diagonal blocks over all indices. The diagonal block
at `k` is a matrix on `{s // s.1 = k}`. Reindexing it by `Equiv.sigmaSubtype k`
with `Matrix.det_reindex_self` gives the matrix `d k`.

`LieBlocks.det_eq_prod` applies `Matrix.det_reindex_self` to the field
`index` and then the field `block`. In `LieBlocks.root_eq_prod` the
residue-normalized absolute value is multiplicative (`map_prod` for the
absolute value `LocalField.residueNormalizedAbsoluteValue F`), and its values
are nonnegative. Hence `Real.sqrt_prod` and `Complex.ofReal_prod` give the
second clause, `a.root = ∏ i, (b i).root`.

## The local constant

`WhittakerProduct.trace_reindex_self` shows that the trace is unchanged by
`Matrix.reindex e e`, by reindexing the diagonal sum along `e.symm`. With
`Matrix.trace_blockDiagonal'`, `ActionBlocks.trace_eq_sum` writes the trace of
the total matrix at each `σ` as the sum of the traces of the blocks. Applying
this to the fixed-source and target actions and subtracting gives
`WhittakerData.character_eq_sum`, `d.character = ∑ i, (e i).character` as
functions on `GaloisSide F`.

The domain of `ε` is an additive subgroup, so it contains this finite sum by
`sum_mem`. `Epsilon.value_sum` shows by `Finset.induction_on` that the value of a
finite sum of elements of the domain is the product of the values. The empty
case is the field `zero`, and the induction step is the field `add`, applied
to an element and a partial sum, both in the domain. This gives the membership
and the product formula of the third clause.

## Reduced and absolute factors

`RootBlocks.deltaII_eq_prod` reindexes the product over the orbits of `r`
along `orbit.symm` (`Equiv.prod_comp`), splits the product over the sigma
type with `Fintype.prod_sigma`, and identifies the terms by the field `terms`.

By definition of `FixedFactors.artin` with fourth term one,

\[
 \text{reduced} = \epsilon(d)\,(A B)^{-1}\,\Delta_{II},
\]

where `A` and `B` are the pairings of the splitting and inverse terms.
`PieceBlocks.reduced_eq_prod` substitutes the product formulas for
`ε.value d.character`, `A`, `B` and `ΔII`, and distributes the product in the
commutative group `ℂˣ` with `Finset.prod_mul_distrib` and
`Finset.prod_inv_distrib`. `PieceBlocks.absolute_eq_prod` casts to `ℂ` with
`Units.coe_prod`, substitutes the Lie product formulas for the source and
target and distributes with `Finset.prod_mul_distrib` and
`Finset.prod_div_distrib`.

## The relative bifactor

For the last clause let `Δ x = (p x).reduced ε d`. For `x y : ∀ i, D i` the
reduced product formula, applied to the block data at `x` and at `y`, gives

\[
 \Delta(x)\,\Delta(y)^{-1}
   = \prod_i \Delta_i(x_i)\,\Delta_i(y_i)^{-1}
   = \prod_i \operatorname{rel}_i(x_i, y_i),
\]

where the second equality is the hypothesis `IsFactor` for each `c i`. The
relative factor of `c i` is
`ΔII(x_i) ΔII(y_i)⁻¹ deltaImp(x_i, y_i)`. Distributing the product and using
`RootBlocks.deltaII_eq_prod` at `x` and `y` and
`PairingBlocks.deltaImp_eq_prod` for `b.cycles x y` gives `b.relative x y`.
