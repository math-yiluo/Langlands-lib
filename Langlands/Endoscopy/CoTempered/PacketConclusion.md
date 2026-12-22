# The diagram with the prescribed bottom arrow

AGIKMS, Theorem 6.5.1, pp. 114–118, compares the two composites at
zero. `MarkedInput.Diagram` keeps the arrow `Z.images.bottom` from
the given compact presentation throughout that comparison. It records
the binary packet identification, the selected image and its scalar
criterion, and `ClassicalConclusion` for those same maps.
The factor multiplying the top then vertical composite is the nonzero
value \(c\) of `X.factors.ratio` at zero. The sorted composite in the
other column has factor \(c^{-1}\) against the maximal one. For even
\(b\) the top acts by the identity on the whole source.

`diagramOfInjective` uses the packet input, agreement with the block
operator, multiplicity freeness of the residual packet and injectivity
of `Z.F 0`. The geometric, analytic, reordering and residual hypotheses
of `MarkedInput` remain assumptions. In particular the conclusion is
conditional on the construction of this input at the mark.

The block model produces the binary identification. The proof obtains
residual duality by complete reducibility, reduces the residual weight
to a single nonzero term, and applies `markedMixed` using the identity
on the equal-exponent pieces. To retain the given bottom arrow,
`AnalyticData.onImage` applies `mixedSpecialization` directly to the
specified presentation. A nonzero vector in the irreducible selected
summand lifts through the vertical map on the selected source. The
top acts there by a nonzero scalar, so this lift supplies the required
nonvanishing test after transport. Uniqueness of the extension at zero
identifies the scalar of this image formula with the one from
`markedMixed`.
