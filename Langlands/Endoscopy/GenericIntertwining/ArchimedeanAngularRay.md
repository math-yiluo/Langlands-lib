# Angular factors on a transported complex chamber

For a pinned path with bounded complex parameter, `PinnedPath.angularAt`
takes the standard spectrum of the angular parameter and transports it to
the source of a Weyl lift. `angularAt_trace` gives its trace duality. With
full split center, `angularAt_line` identifies the block on each signed
absolute line as a single character of radial exponent zero, of the original
level degree. On the unit circle its character agrees with the original
parameter evaluated on the line.

The proof uses `complex_angular_spectrum` for positive lines and the inverse
character for negative lines. The level degree is unchanged by negation.
Transport back to the original ray cancels the change of normalization.

`RootModel.ComplexChartsAt` describes the geometric input on each adjacent
crossing in the new realization. It requires a complex rank-one map at the
transported coroot, compatible real coordinates for its lower and upper
root groups, and the indicated diagonal values on the circle.
`PinnedPath.angularAt_roots` proves `ComplexRoots` for the transported
spectrum given these charts, a lift with representative one, full split
center, `EvenEntries`, and the circle action on the torus blocks. It uses
`rayAt_bijOn` to find the line, `coroot_at` for the scale of the root map,
and `TorusAction.on_lattice` to extend the block action to this line. The
construction of the geometric charts is a separate input.
