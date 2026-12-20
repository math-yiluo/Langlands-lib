# Change of coordinates for the twisted GL character

This is a transport argument for the twisted Aubert comparison in AGIKMS
§4.1 (pp. 80–81) and its use in Theorem 5.4.1 (pp. 102–103).
`GLTransport D y x H` uses the GL data of an arbitrary source key \(y\)
and target key \(x\) of the same table. It specifies a supported cut
complex at the target degree and two continuous group isomorphisms
\(s,t\) from the group of the complex to the two GL groups. Each
intertwines the twist. The input representation with its operator is
identified with the pullback along \(s\) of the representation with
extension at \(y\). A `GLComparison` gives such data by `transport`.

Both `inputTrace` and `cuts` pull tests back by \(t\) and use the
pushforward of the target Haar measure by \(t^{-1}\). The former is the
twisted trace on the input of the complex. The latter is the signed sum
on the reflection-stable cuts. The equality `euler_eq_cuts` uses
`GLComplex.trace_cuts` with these same choices.

The change of GL coordinates is \(e=s\circ t^{-1}\).
`changeGL_twist` follows from the two twist compatibilities. `SameHaar`
requires that \(e\) send the target Haar measure to the source Haar
measure. Under this hypothesis `inputTrace_eq` identifies the input
trace on \(f\) with the extended character at \(y\) on \(f\circ e^{-1}\).
The proof first transports the twisted action along the representation
equivalence. Changing variables by \(s\) then gives precisely this test
and, by composition of pushforwards, the specified source measure.

For a `GLComparison`, `SameMatching` requires that this change of test
and the identification of the two classical groups preserve principal
matching from the target to the source. `principalKeys` supplies the
matched source test and the equality of extended traces. Neither
compatibility of measures nor compatibility of matching follows from
the choice of two GL charts alone.

Finally `GLTransport.signed` proves that on every test the cut sum
equals \(\beta\) times the target extended character under `Detects β`.
This hypothesis supplies an intertwiner from the terminal quotient to
the target and comparison on a vector with nonzero image. The
intertwiner is nonzero, so `GLComplex.resolves_comp` gives a resolution
using irreducibility of the input and target. Applying
`TraceDiagram.alternating_signed` and changing variables by the target
chart proves the formula. It does not compute the detecting vector or
require temperedness of the source.
