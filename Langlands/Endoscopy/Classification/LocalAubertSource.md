# The twisted Aubert complex in source coordinates

`Langlands.Endoscopy.Classification.LocalAubertSource` works in
`PacketTable.GLTransport`. The constructions are coordinate identities for the
principal case of Xu, *On Mœglin's parametrization of Arthur packets for p-adic
quasisplit Sp(N) and SO(N)*, Canad. J. Math. 69 (2017), Appendix A, (A.1). They
allow the comparison used in AGIKMS, arXiv:2410.13504v3, §7.6(c), to start at the
key carrying the input character.

Let `Y : GLTransport D y x H` and let `h : y.G = x.G`. The transport `Y.atSource h`
from `y` to `y` keeps the complex, support, input and operator. It uses the source
chart and its twist compatibility for the output too. The definition unpacks the
keys and identifies their group indices using `h`.

## Input trace

`Y.atSource_inputTrace h` identifies `(Y.atSource h).inputTrace` with
`(D.L y).extendedTheta`. The coordinate change with equal charts is the identity
by cancellation of a chart and its inverse. It preserves the Haar measure by
`Measure.map_id`. Apply `inputTrace_eq` and cancel the chart change on the test
function using extensionality.

## Cut distribution

Given `hm : Y.SameHaar`, `Y.atSource_cuts h hm f` states that the source cut
distribution on `f` equals `Y.cuts` on the pullback of `f` along `Y.changeGL`.
The proof compares both Haar measures after mapping to the general linear group
of the common model. Substitute `hm` and use `Measure.map_map` and cancellation
of the source chart. The two test functions pulled back to that model also agree
by cancellation of the target chart. Rewrite both cut distributions by
`euler_eq_cuts`. They are now evaluations of the same alternating trace diagram.
Substitution for equal measures and congruence for the test function give the
claimed equality.
