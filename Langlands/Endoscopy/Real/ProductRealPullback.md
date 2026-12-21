# From the chamber-based trace to a genuine Cartan parameter

`Frame.toTorus` collects the frame characters into a continuous map from the
compact Cartan to the product of circles. Each character takes values of
modulus one by compactness. Pulling `torusBase e` back along this map gives
the base of `weightLift e`, since its exponents subtract the half sum.

`Frame.BasedParameter` compares a genuine character on the $Q$-cover with an
ordinary torus character. A real Weyl translate must be the cover character
obtained by pulling the ordinary character back to the Cartan and changing
the positive system from $P$ to $Q$. Its `basedTrace` must agree with the
trace on the circle of the specified orthogonal Weil representation. This
condition uses only the angular part of the standard representation and the
cover comparison. In particular, it does not assert an identification of
packets.

Given `AngularFactors` of a discrete sum, `SpectralParameter.based` and
`BasedParameter.spectral` prove equivalence with the differential and central
character criterion of `ProductRealTransport`.

* Starting with a differential, use the signed placement and compare the
  bases on the identity component. For a disconnected Cartan use the given
  comparison on the central lifts as well. Reassemble the genuine character
  from its base.
* Starting with the pullback, `basedTrace_iff` recovers the shifted integer
  exponents. The translated character therefore has the differential of a
  signed placement. Existence of the original differential and the Weyl
  transport formula identify its translate with this differential. Uniqueness
  on the zero Lie algebra suffices because the compact Cartan has trivial
  split central component. Real Weyl transport fixes the canonical central
  lifts and the character for the change of positive system is trivial there.

`BasedParameter.occurs` applies `SpectralParameter.occurs` to this comparison
for a discrete series with the stated strongly regular character formula.
The formula and the independence of the frame forms are hypotheses. The full
signed spectrum in the trace test may contain both type D sign parities. The
transport in the cover comparison always uses the actual real Weyl group.
