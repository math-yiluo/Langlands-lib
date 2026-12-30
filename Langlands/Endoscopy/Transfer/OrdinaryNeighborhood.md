# Ordinary local transfer near the identity

`Exponential.OrdinaryNeighborhoodStatement` relates the ordinary pinned
Lie comparison to `Descent.AtIdentity` for a `LocalMatching` over a
nonarchimedean local field of characteristic zero in `Type`. It asks for
one source chart, one target chart, an auxiliary lift and a single
neighborhood supporting `Exponential.Row` for every strong auxiliary row
there. These data include both rational transversals and equality of the
corresponding quotient measures.

## Hypotheses

The eight explicit inputs are `Tempered.GeometricChartStatement`,
`Tempered.SmallStableStatement`, `Tempered.StableDiscriminantStatement`,
`Tempered.OrdinaryCutoffStatement`, `Tempered.QuasiSplitRowsStatement`,
`Tempered.ImageDescentStatement`, `Tempered.OrdinarySourceChartStatement`
and `LieTrace.OrdinaryBoundsStatement`, all at the indicated small universes.

The context $C$ uses the algebraic closure, has a connected reductive
quasi-split group $S$, carries roots, and satisfies `RelativeWellDefined`.
For the group factor data $B$, `SpectralAuxiliary` requires `B.AuxiliaryOn`
for every diagram, using the spectral norm topology extending the local
field norm. The Lie data $D$ satisfy `OrdinaryGeometry` and
`OrdinaryComparison` for the two kernels, with a third kernel on $S$
giving `C.Compatible`. The group factor $\Delta$ satisfies `B.Absolute`.

`OrdinaryAlignment` spells out where the group data must agree.

* All three twists and the source character are trivial. Each strong
  auxiliary row projects to a `QuasiSplitRow`. Every matching group pair
  has a strong auxiliary row over its target. For each strong row, its
  rational norm locus equals the matching locus defined by $C$.
* Near the auxiliary identity the raw coefficient on each prescribed
  representative equals $b\Delta$ evaluated downstairs, for **one**
  $b\in\mathbb C^\times$. This condition includes the normalization of
  the auxiliary factor, the twist root and the fourth term in `rawFactor`.
* Ambient Haar measures on source and target agree with those of the
  kernels. For each regular exponential pair in the stated domains, the
  source full centralizer Haar measure and the target projected neutral
  Haar measure agree with the corresponding Lie stabilizer measures in the
  sense of `HEq`. The target condition applies when the projected neutral
  group is the full centralizer.

## Conclusion and origin

The new Lie data $E$ have the same rows and images as $D$ and one
nonzero scalar times its factor. They retain the geometry and kernel
comparison. The neighborhood for $E$ satisfies `Neighborhood.Relative`,
the cross-product identity for any two matching pairs, including pairs
on different rows. With `LieTrace.OrdinaryImplicationStatement` the
conclusion gives a matching test near the identity for each source test,
where the neighborhood in `Descent.AtIdentity` may depend on the test.

This is an internal reduction. The ordinary source chart comparison gives
the rescaling and the implication from group matches to Lie matches.
`SourceClassesStatement` and `TargetClassesStatement` describe transport
of the rational classes. Uniqueness in the quotient integration formula
explains why the Haar comparisons above suffice. `ExponentialTransferStatement`
then uses relative comparison and ordinary Lie transfer. The statement
does not construct the initial pinned data or derive the alignment for
an arbitrary choice of factors.
