# Generic frames on geometric curves

Let \(X\) be integral and smooth of relative dimension one over an
algebraically closed field \(k\). For a group scheme \(H\) over \(X\) whose
generic fibre is a torus, `genericFrame` gives a section of any fppf
\(H\)-torsor over the generic point. This is the generic triviality used
when describing a Picard torsor by modifications at closed points.

The proof of `curveDimensionLEOne` takes an affine neighbourhood of the
generic point. Smoothness gives Krull dimension one for its coordinate
ring, which is a finite type integral \(k\)-algebra. Its fraction field
is finite over a rational function field in one variable. Transporting
this finite extension to the stalk at the generic point lets us apply
`Langlands.FieldTheory.functionField_dimensionLEOne`. The norm criterion
then gives a section of the generic pullback by `torusTorsor_section`.
Adjunction expresses it as a morphism over \(X\).

For any locally finite type \(Z\to X\) with a specified generic section,
`spreadFrame` extends the section over a dense open. The identities
`spreadFrame_over` and `spreadFrame_generic` record the structure map and
the restriction to the generic point. This construction uses spreading
out from the stalk of the integral scheme.

If the underlying space of \(X\) is Noetherian, `spreadFrame_complement`
shows that the omitted set consists of finitely many closed points. In
dimension one every irreducible closed subset is minimal or maximal.
A maximal one is the entire irreducible space and must meet the domain.
Thus all irreducible closed subsets of the complement have height zero,
and Noetherianity gives the assertion. This last argument works over
any base field under the indicated geometric hypotheses.
