# Orienting a splitting by a ground-field matrix model

Let \(F\subset K\) be fields and \(G/F\) an affine group scheme with an
isomorphism \(f\colon\mathrm{SL}_{2,F}\simeq G\). `binaryModelIso` is the
comparison from the split model over \(K\) to the base change of \(G\).
`binaryModelIso_square` identifies the diagonal inclusion with the base
change of the diagonal inclusion followed over \(F\) by \(f\). It uses
`SpecialLinearTitsCocycle.diagonalTorus_baseChange` for the standard model.

Given a point representation \(M\) that recovers the split matrix on each
point under this identification, `exists_upperRootModel_of_iso` supplies
`GaloisPinningData` and an `UpperRootModel`. This is the based root datum
and an initial pinning for the rational splitting construction of
Langlands–Shelstad, *On the definition of transfer factors*, §2.1. The
initial root vectors have no asserted rationality.

More generally `exists_upperRootModel_of_square` needs a ground-field
torus inclusion and a compatible square of model isomorphisms over \(K\).
The diagonal torus transports to a split maximal torus. From
`SpecialLinear.FinSucc.exists_coordinateRootDatum` choose the simple
root numbered zero and use `coroot_eq_corootChar` to identify its
coroot. Transport the reduced root datum and its base through the torus
isomorphism, keeping the root index. Finally `RootPinning.ofSplitMaximalTorus`
provides the initial trivializations of the simple root spaces.
