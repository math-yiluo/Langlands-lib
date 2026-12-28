# Common product charts for the bounded packet table

`OrderedRowChartsStatement` is a derived compatibility result for the
ordered endoscopic cuts in the co-tempered packet comparison. The
matching chart used on a product of groups can also be used on the
tensor tests of the packet table.

The first assertion takes a `ProductChart` on any ordered cuts and
gives a `GroupChart` for the same rational matching datum, with the
same classes and the same source test map. Its target map needs only
the tensors of two connected tests. No linearity or uniqueness of the
choice of target representatives is asserted.

For a degree bound \(n\), `Rows` chooses one `View` at each component
representative of a tempered or co-tempered key of degree at most \(n\).
The view contains the cuts, matching datum, product chart, local
solutions and grid span. Since the range condition is a proposition,
a key that belongs to both classes uses the same view.

`Descent` requires the standard cuts or component induction formulas
of `OrderedCutModels.Standard`, the Weyl row relabeling, group kinds,
Levi charts, radical conditions, measured descent and orbital lifts
with compact averages. For a swap it also requires equality of the
sets of weighted orbital triples with those of the tempered original
whenever the determinant, ordered groups and twisting characters agree.
The lists within each triple retain multiplicities.

Over a field of characteristic zero, assuming the indicated comparison
lemmas, presentations and ordinary catalog when applicable, the second
assertion gives both `Inputs` for the specified operator models and
`OriginalRows` for the swap on the chosen co-tempered cuts. It applies
the criterion of `OrderedCutModels` using the product chart at the
tempered original to supply the matching chart there.
