# Upper rational splitting for the elliptic binary torus

Let \(F\) have characteristic zero, let \(d\) be a nonsquare in \(F\),
and take a separable closure \(K\) and an embedding
\(\tau:F(\sqrt d)\hookrightarrow K\) over \(F\). For every \(t\in F^\times\),
`upperPresentation τ t` supplies an `UpperRootPresentation` for the
simply connected derived cover in `ellipticChoice F d`. It includes a
rational splitting, an ordered eigenbasis point, its conjugating torus
isomorphism and the upper root formulas. It depends on no regular orbit
or lift. The construction uses choice and makes no uniqueness assertion
for the pinning.

This realizes the splitting and change of torus in Langlands–Shelstad,
*On the definition of transfer factors*, §§2.1 and 2.3, in the quadratic
multiplication model. The proof proceeds as follows.

1. `matrix_basePoints` compares the matrix of a point on the pullback
   model with its coefficient matrix. On each entry both evaluations
   pull back the same regular function along the projection and use the
   global sections isomorphism of the field.
2. `binaryModelIso_matrix` applies naturality in the target and cancels
   the two inverse model isomorphisms. Since the ambient special linear
   group is simply connected, the composite projection from the derived
   cover is an isomorphism. Its inverse therefore gives an oriented model
   with the prescribed point representation `coverMatrix`.
3. `exists_cover_upperRootCoordinates` normalizes the pinning with the
   scaled maps of `UpperRootModel.coordinates`. The construction
   `UpperRootCoordinates.presentation` proves rationality and provides
   the ordered eigenbasis conjugation. This gives the input for
   `UpperRootPresentation.lift_factors` and `UpperRootPresentation.lift_classical`
   under their local hypotheses.
