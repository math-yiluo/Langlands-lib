# Common matrix coordinates for two chart origins

Let a generic chart and a split chart have the same subsystem labels. The
structure `OriginMatrices` gives them a common choice of integral Chevalley
matrices and field realizations over the separable closure of the local field
and the algebraic closure of the finite field. This construction uses the
chosen chart vectors without imposing bracket normalization on them.

## Choice of pinnings

Keep the simple base on the generic side. `Chart.transportedBase` maps it to
the split side using `LeviCoordinates.datumEquiv`. Its support consists of
exactly the roots whose labels on the generic side are simple, by
`Chart.transportedBase_mem`. In each chart the nonzero vectors on the labelled
root lines now define a pinning by `LeviCoordinates.RootVectors.pin`.
`OriginMatrices.nonempty` applies `LeviCoordinates.liftedData` to the first
pinning and uses `CommonChevalley` to restrict the representation to both
data. The groups exist by `nonempty_chevGroup`, since the character lattices
are identified with the finitely generated ambient lattice.

## Tangent matrices

The linear maps `X` and `Z` undo the field base-change identifications and use
`pinnedLieMatrix` in the two pinnings. `X` first undoes the conjugation by the
generic chart point. Both maps send the bracket to the matrix commutator by
compatibility of base change, conjugation and the pinned representation with
the Lie bracket. The file also records injectivity of `Z`.

For a toral vector the diagonal entry at each index is evaluation on the same
ambient weight for both groups, by `pinnedLieMatrix_toral_coords` and
`CommonChevalley.wt_eq`. Thus an integral toral functional gives both matrices
by changing coefficients in a single diagonal matrix. The coroot calculation
uses the integral root datum pairing for those entries.

`firstPower` uses `CommonChevalley.e_eq` to give an integral lift of both first
divided powers at any common label. For simple labels the pinned vectors are
exactly the chart vectors, so `simple` gives simultaneous lifts of their
matrices. On an arbitrary root line `rootLine` expresses the two matrices as
separate scalar multiples of the two specializations of one integral matrix,
using `pinnedLieMatrix_root`. This last assertion leaves the two scalars
unrelated.
