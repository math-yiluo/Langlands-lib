# Restricting transfer tensors to discrete tests

Arthur, *A stable trace formula I*, §1, pp. 13–14 and 24–25, specifies
the central test domains and extension by units. Section 4, pp. 61–62,
uses products for ordinary transfer. To evaluate the discrete terms in
§7, (7.11), p. 101, the source and auxiliary tensors have to give tests
on the corresponding height domains. `DiscreteInduction.Coordinates`
gives the pointwise maps for this comparison.

`source T` uses the local label and component localization of each global
component of the K-group. `target T` uses the unique auxiliary component
and its localization. The tests carry the central characters of
`TransferSetup`, including the auxiliary character on the target.
At a point \(y\) of the local height domain in component \(i\), take
\(x=\mathrm{ofPlaces}(y)\), equal to the identity outside the level.
Write \(x_v\) for its image under `ComponentLocalization.atPlace` and
\(j_v\) for the corresponding label. On an elementary block tensor the
restriction is
\[
 f_\infty((j_w)_{w\mid\infty})((x_w)_{w\mid\infty})
 \prod_{v\in V,\ v\nmid\infty} f_v(j_v)(x_v).
\]
`joint` uses a single test on the whole infinite product. `eval_tprod`
proves the product formula by the tensor product of evaluation
functionals. `restrict` applies this linear map pointwise. No measure
factor enters this restriction.

`Fits` requires the same place set and membership of each restriction
in `CentralDatum.Level.space`. This includes the central test condition
and membership of the unit extension in the image of central projection.
`fits_of_tprod` reduces these obligations to elementary block tensors by
linearity and submodule closure. Under `Fits`, `atLevel` gives the tuple
of local tests and `adelic` extends by the units of the discrete level.
`unique` proves equality with any level realization with the indicated
values by extensionality on components and points. This does not establish
`Fits` for particular levels, coverage or comparison of orbital integrals.
