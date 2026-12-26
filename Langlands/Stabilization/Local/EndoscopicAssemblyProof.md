# Proof of the almost compact transfer construction

`TransferChart.endoscopicAssembly` proves `TransferChart.EndoscopicAssemblyStatement`,
the simultaneous transfer and induction statements of Mœglin–Waldspurger, vol. 2,
VIII.3.4–5, pp. 963–965, in height coordinates. The proof works one height at
a time: `TransferChart.transfer` applies the compact transfer to each height
component `M.orb.component y` of an almost compact class.

If two classes have the same transfer, the injectivity of the compact transfer
in `Diagram.Image` and of `coord` identifies their components at each height.
By `Geometric.eval_component` the component at the height of an orbital form
has the same value on that form as the class itself. Separation of almost
compact classes by their orbital values (`orbitalQuotient`) recovers the
classes. This proves `transfer_injective`.

For existence, membership of each slice of the extended family in
`Diagram.simultaneous` puts its elliptic part in the image of the compact
transfer. Choose inverse classes for all heights. The uniform inverse transfer
bound `bound`, applied to the common levels given by `Admissible`, provides
representatives invariant under one compact open subgroup. `HeightChart.glue`
then gives an almost compact test whose slice at each height is the chosen
representative cut at that height.

To verify the transfer of a slice, `cut_eval` expands each matching evaluation
by its matching row. All source terms of the row have the height of the
evaluation, by `height`, so the indicator of the slice factors out of the row.
Where this height is the height of the slice the indicator is one; elsewhere
both sides vanish, the transferred side by the factor and the prescribed side
by the support condition in `Admissible`. Stable determination by the matching
rows (`determines`) finishes this step. `lift_exists` records the result, and
`endoscopicTheta` takes the resulting class for each input. Transfer
injectivity proves its additivity and homogeneity and the uniqueness in
`AssemblyStatement`.

Finally, for `InductionStatement`, transfer both sides to an arbitrary
elliptic datum of the smaller Levi. Use its occurrence upstairs, the assumed
commutation of the constant term with transfer, and the assumed identity of
VIII.3.3 (i) for the first maps. Linearity of transfer and the defining
transfer equations of the maps downstairs identify the terms. Injectivity of
transfer downstairs concludes the proof.
