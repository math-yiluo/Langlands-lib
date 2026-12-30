# From transfer tensors to projected tests through the height domain

`RealizedComparison` gives a geometric realization and a restriction map
to each matching central datum. Their composite is the projected
realization. In particular, two tensors with the same geometric values
give the same projected test.

## Height tests

Fix transfer levels $L_v$, a central character and a finite set $V$
containing the infinite places. `model` uses the product maximal compact
subgroup `RealizedTests.archCompact` at infinity. The central height
condition, `RealizedTests.smooth` and `RealizedTests.compactSupport`
give the `HeightRows.HeckeModel`. Its test space is the geometric Hecke
space on the height domain. `toHeight` is the restriction of the product
evaluation. The proof that it lands in this space uses central
equivariance and two-sided compact finiteness in `RealizedTests.geometric_mem`.
`toHeight_surjective` applies `RealizedTests.lift` to the whole Hecke
space, including the height restriction.

In transfer coordinates `source_tprod` and `target_tprod` evaluate the
product over blocks. There is one factor at infinity, evaluated jointly
on the indicated tuple of components. The auxiliary realization uses the
auxiliary torus and its character. It includes the prescribed summand and
is zero on the other tuples. `source_surjective` holds on the entire source
space. `target_range` identifies the auxiliary image exactly with the
tests supported on the designated tuple (`HeightRows.OnTarget`). When the
auxiliary global index type is a subsingleton, `target_surjective` gives
surjectivity onto the entire auxiliary space.

## Restricting a height test

Assume `RealizedLevels.Matches` for the component and its central datum
$A$, and `ArchFits` for its compact group at infinity. At any level $L$
of $A$ displaying all infinite places, `component` evaluates a height test
on the tuple of localizations of that global component. It converts the
argument from the local height domain by the inverse of `domainEquiv`.

The formula defines a linear map into $L.\mathrm{space}$. To prove
membership, take a preimage under `toHeight`. By `level_domainEquiv`
the restriction equals the realization of this tensor, which belongs to
the level space by `RealizedLevels.fitsStatement`. Thus extension by the
outside unit belongs to the image of the central projection. The formula
for the map itself is independent of the preimage. `component_toHeight`
proves the factorization, and `component_target` uses the auxiliary block
inclusion to obtain it in the original target coordinates.

## Adding good places

`enlargeHeight` is linear enlargement by the prescribed units. Its
pointwise formula is `RealizedTests.enlarge`, extending the old function
by zero outside the smaller height domain and multiplying by the units at
the added places. Taking a preimage under `toHeight` and using
`geometric_transition` proves membership in the larger Hecke space.
`enlargeHeight_toHeight` and `target_transition` give the two tensor
transition identities.

For nested levels with the prescribed outside subgroups and good added
places, `adelic_enlargeHeight` proves that enlargement followed by
component restriction gives the same adelic extension as the original
restriction. Surjectivity reduces this to `RealizedLevels.enlargement`.
`lift_enlargeHeight` then applies the common section of the central
projection via `Level.lift_eq`.
