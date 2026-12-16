# A singleton shift with unweighted residues

`HeightIntervalChart.SingletonMove` gathers the geometry of `blockSum_shift`.
The relative slope of one singleton against every other interval is a common
positive number. The aligned pairs are oriented, every nonzero pole order
starts at this singleton, and all marked crossings are interior. Their target
real centres are distinct with pairwise differences of absolute value less
than one half. `centreAt` gives the real centre at any strip coordinate.

`DatumGramContour.HasBlockStrip` asks for polynomial bounds on the cleared
coefficients on the auxiliary discs, sign reversal along the aligned
equalities and a holomorphic clearing of each translated block sum for
every smooth compactly supported profile. The theorem also uses compatible
cuspidal labels, equal for each marked pair.

`HasBlockStrip.profileGapLimits` evaluates the regular numerator from
`HasAlignedStripBounds.exists_regular_limit` at the crossing root. Its real
part is independent of the imaginary line coordinate. Separation allows
`tendsto_singletonGap_mul` to divide out all the other gaps. The crossing
chart identity gives the translated limits on the entire shorter plane.

`HasBlockStrip.shift` then combines `blockSum_shift` with
`groupedEntry_residue_blockSum`. The upper entry equals the lower entry
plus a sum over shorter labelled charts. Each summand is multiplied by
$2\pi\sqrt{m_j m_h/(m_j+m_h)}$ and keeps both the original Laplace weight
and the translation factors. Its new coefficients are precisely the
transverse residues of the old coefficients. The strip conditions on the
old coefficients are explicit hypotheses and no bounds on the new ones
are asserted here.
