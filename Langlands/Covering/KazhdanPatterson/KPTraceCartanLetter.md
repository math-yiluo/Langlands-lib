# Compact letters and transfer of spherical words

`kpTraceCartanTransfer` is a condition on a complex linear map $T$ between
function spaces. For each dominant tuple it asks for an ordinary normalized
Cartan function whose image under $T$ is the corresponding normalized
covering function. The basis values here are those of
`KPSphericalHeckeTransferStatement`. This condition alone does not include
multiplicativity or an orbital integral assertion.

`kpTraceCornerLetter` evaluates a compact Hecke test or its adjoint according
to a Boolean flag. For a normalized compact double coset with real scale, the
adjoint replaces the representative by its inverse. This follows by inverting
the two level factors in reverse order and using the reality of the scale and
of the Haar volume. `kpTraceInsert.cornerLetter` then uses
`kpTraceInsert.doubleCoset` to identify the insertion with convolution by a
central spherical coset function with the specified value.

For a dominant tuple $a$, put $d(a)=$ `kpDiagonalHalfModulus F a`.
`kpTraceCartanTransfer.inverse` constructs, for either flag, a related pair
of functions taking values $1$ and $d(a^n)/d(a)$ at the respective
representatives. For the adjoint flag it starts with the reversed inverse
tuple and applies the conjugation results of `KPTraceDualTuple`. Dividing
both functions by $d(a)$ gives exactly the scales of the ordinary compact
coset and `kpCoverStandardTest`. At the identity tuple, uniqueness and the
value $d(1)=1$ give `kpTraceCartanTransfer.unit`.

`kpTraceCartanTransfer.word` assumes the map takes spherical functions to
spherical functions and preserves their convolution. The integral splitting
has the ordinary integral subgroup as base. The hypotheses include the
torus pairing formula and the central kernel condition on the cover, as
well as agreement of the levels and ordinary standard diagonals under the
coordinate changes. Starting from the two spherical units, for **every
ordered word** in the standard tests and their adjoints, the ordinary result
is spherical and $T$ takes it to the covering result in local coordinates.
The induction acts first by the tail of the word. The single-letter step
uses the pair above, closure under spherical convolution on the ordinary
side, and multiplicativity of $T$. The cover coordinate change respects
products and inversion, so it commutes with inserting the compact test.
