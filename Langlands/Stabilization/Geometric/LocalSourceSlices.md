# Test restrictions at every height

Arthur, *A stable trace formula III. Proof of the main theorems*, §3,
pp. 27–29, describes two null spaces by central translates of unipotent
orbital integrals. He also uses the unstable part of the larger space for
the principal stable map. This module expresses those restrictions on
inverse-character tests of compact support modulo the specified centre.

For a source group `X` with central data `C`, `sliceClass y` sends a test
to the compact orbital class of its slice at rational height `y`.
`zeroTests` imposes the parabolic restrictions on every slice.
`doubleZeroTests` uses all basis vectors, so lies in `zeroTests`.
`unsZeroTests R` imposes the parabolic restrictions together with vanishing
on the stable rows of `R`.

The translated bases, parabolic labels and indexing of central translates
are inputs as in `LocalTestDomain`. To use Arthur's spaces one takes all
required translates and their corresponding bases. The comparison assumes
each translated centre agrees with a specified occupied fibre of the
ambient height parameter. On each basis vector `SourceHeight.slice` makes
the value zero off that fibre's height. Thus the intersections over all
heights amount to testing each translated vector only at its own height
(`mem_zeroTests` and `mem_doubleZeroTests`).

`doubleZeroTests_germs` applies the compact germ criterion at that height.
Local constancy identifies its regular values with those of the original
test near the centre. Conversely each sliced row is a height indicator
times the original row, so vanishing of the original germs implies all the
compact criteria. The same indicator identity for stable rows proves
`slice_stable` and `mem_unsZeroTests` without any hypothesis on the
translated bases or choice of representatives of central heights.
