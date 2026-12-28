# Regular orbital products in ordinary transfer

Arthur, *The Endoscopic Classification of Representations*, §3.2,
p. 134, evaluates a stable linear form on the global transfer in (3.2.3).
`HeckeOrdinaryRowsStatement` is an algebraic step in using this transfer
on Hecke tests. It compares products of local matching rows with products
of stable orbital evaluations. It applies in particular to an index set
consisting of the finite places and one joint infinite block.

Let `A` and `B` be the two orbital families and `M` the local matching
rules. `H : M.Inputs E` supplies existence of local transfers, determination
of stable classes by the strongly regular rows and matching of the two
reference tests outside the finite set `E`. A choice `p : Points M Y`
assigns to each global evaluation in `Y` a strongly regular row at each
index. The orbital value of the target reference vector must be one at
almost all indices for this evaluation. `Points.source_unit` deduces the
corresponding assertion on the source from local matching of units.

The three linear maps `source`, `target` and `value` take restricted
tensor products of the local matching rows, stable orbital functionals
and functionals on the stable quotient, respectively. The exceptional
set for the unit values can vary with the evaluation. In each case
`HeckeAuxiliaryRead.tensorValues` evaluates a pure tensor by the finite
product once the stage contains that exceptional set.

`target_eq` identifies `target` with `value` after taking the quotient.
For `source_eq`, write the global transfer as the restricted tensor of
local transfers, compose it with the source quotient and the evaluation,
and use `localMap_spec` on every factor. This gives `source` on arbitrary
tests by functoriality. In particular the two products agree on matching
tests, with no surjectivity requirement on the choice of rows.

For the converse `p.Realizes E` requires that every prescribed pattern
of regular rows on a finite stage containing `E` occurs at some evaluation
with target unit values one off that stage. Local determination separates
the local stable quotients. `tensorValues_injective` then separates their
restricted tensor product. The quotient criterion `H.matches_iff` gives
the matching criterion `Points.matches_iff`. The statement assumes neither
that a particular class of global points realizes these patterns nor that
local transfer follows from the tensor argument.
