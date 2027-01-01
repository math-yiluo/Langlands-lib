# Choosing the product rows from the original Levi classes

At a change of level in the geometric comparison one must distinguish
the terms retained from the original places from the other terms of
the enlarged lists. This construction combines `GlobalWeylFamily` and
`ProperProductRows` for the ordinary transfer of Arthur's *A stable
trace formula I*, §8, (8.1). It treats the retained terms.

`ProductLift` distinguishes the two possible types of position. At a
distinguished position it requires the stable tensor identity of the
Levi. At a proper position it uses `ProperLift` for the auxiliary
transfer and coefficient family of that very position.

Given product data, measures and independence on the finite Hecke
space, `rows` selects `distinguishedRows` or `properRows` and `pairs`
selects the corresponding generators. `atTest` computes the original
test after restriction. In the distinguished case it uses the restricted
test itself. In the proper case `proper_atTest` uses its fixed linear
match. Both transport along the equality of the original place sets.

`HasRow` means equality of the direct transfer row with the supplied
vector, or the `AddedRow` identity on matching pairs for a proper
datum. `realizes` evaluates this row on the selected generators when
the vector comes from the splitting model via a class bijection.
`extra` shows that a nonzero row suffices for membership in the extra
domain. The distinguished domain is the entire fibre. For a proper
position the assertion follows from `ProperLift.extra`.

`Original.Levels` requires measurements for all Levis including the
ambient group, stable tensor compatibility for the quasi-split ones
and a proper lift at the enlargement of each original proper class.
`Levels.old` uses the quasi-split condition built into `LeviLists.Old`
in the distinguished case. For each position of a normalized global
comparison, `Levels.atPosition` uses `Comparison.product_range` to
find an original preimage and transports its lift. This makes no
assumption of proper lifts for the remaining enlarged classes.
