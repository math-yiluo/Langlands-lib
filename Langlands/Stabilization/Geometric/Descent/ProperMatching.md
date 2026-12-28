# Matching entries in a common descendant

The change of indices in James Arthur, *A stable trace formula II. Global descent formulas*, §6, pp. 73–74, (6.1)–(6.2), gathers terms attached to the same global semisimple class. This module derives injectivity and termwise equality for that change under explicit compatibility of descendant models.

## Models and their comparisons

Consider an ordinary coordinate in a case of a resolved coefficient system with a `ProperRow.Model` for each proper row. A lift records a row and one of its global stable lifts with nonzero indicator. Its key is the actual endoscopic representative index, base component and stable class of rational points. `Classes` is the range of these keys. `anchor` chooses one lift with the specified key. An `Entry` adds a member of the finite global unipotent orbit to a lift. A `Target` consists of a class and any stable unipotent label in the descendant of its chosen lift.

`Matches` supplies a `Model.Match` from each lift to the chosen one at its key. A match requires an isomorphism of the neutral centralizers, an equivalence of their rational component groups and an `EllipticTransport` between the descendant bases. Its left and right families are the ones in the models and their invariant forms agree on admissible tests. The stable labels of the source orbit must map to unipotent labels, preserving the original auxiliary pair under Jordan decomposition. These are geometric, basis and invariant comparison inputs. No identity of the stable coefficients or of the weighted summands is a field.

## Consequences

The transported orbit labels form an embedding by injectivity of the extended basis transport. Their coefficients agree by the stable comparison for `EllipticTransport` applied at labels over the identity. Semisimplicity gives reductivity of the neutral centralizers, so their arithmetic factors agree by isomorphism invariance. The component group orders agree by the given equivalence. Equality of the original auxiliary pair identifies both the outer order and the transfer factor. This proves `Model.Match.summand_eq` and hence `totalTerm_regroup` for every entry.

`regroup_injective` recovers a lift from its original auxiliary pair and class. The pair determines the row, since it has a unique target. Within a fixed row the global class determines the lift. The embedding on the remaining orbit indices then recovers the entry. This proves absence of duplicate terms. Coverage of the required unipotent labels in a class and finiteness across classes are separate issues.
