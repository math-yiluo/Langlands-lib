# The norm-one slice of a real similitude group

For `similitudeReal σ h`, `Langlands.RealReductive.Bridge.zeroGroup_eq_normOne`
identifies two subgroups. Wallach defines `⁰G` by the squares of continuous real
multiplicative characters in *Real Reductive Groups I* (1988), §2.2.2, p. 48.
The Library's `Langlands.Shimura.KottwitzReal.normOne` is the subgroup where the
multiplier has absolute value one. The real similitude construction and the twist
by the image of the imaginary unit come from Kottwitz, *Points on Some Shimura
Varieties over Finite Fields* (1992), §4, pp. 385–386.

The multiplier character gives the inclusion of `⁰G` in `normOne σ`. For the reverse
inclusion, absolute values of real character values on compact subgroups are one. Indeed,
all positive and negative powers of such a value lie in the compact absolute-value image.
Write a norm-one element as `k exp X` by the Cartan decomposition. The compact factor
`k` lies in `⁰G`, hence in `normOne σ`, and so `exp X` also lies in `normOne σ`. The
exponential is a square, which forces its multiplier to be positive and therefore one.
At multiplier one the Cartan involution acts by conjugation by the image of the imaginary
unit, hence leaves character values unchanged. It inverts `exp X` because `X` is in the
self-adjoint Cartan eigenspace. These two equalities force the square of every real character
to be one on `exp X` and thus on `k exp X`. The argument applies to either sign of the
multiplier of the original element.

`normOneZeroGroupEquiv` is the identity on underlying points with the subgroup types
identified. Its pushforward preserves Haar measure, with the original scale.
`hasTraceOn_map_normOneZeroGroupEquiv_iff` uses the associated measurable equivalence to
compare integrability and the Bochner integral on each Hilbert vector. The same operator
witnesses the trace-class condition and trace on both slices.
