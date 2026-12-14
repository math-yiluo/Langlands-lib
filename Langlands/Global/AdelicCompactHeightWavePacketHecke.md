# Finite sums of translates on one-dimensional height packets

`finiteRightTranslateSum` sends an adelic function $f$ to the sum of
$a_i f(g u_i)$ over a finite set. This includes the finite sums arising
from a Hecke action on vectors fixed by a compact open subgroup.

Suppose a line has a compact height majorant at its real shift.
`IsIwasawaCompact.summable_compactHeightLine` obtains absolute domination
at any imaginary translate by using the majorant on a singleton. The
imaginary height factor has norm one. If every twisted section has scalar
$m(t)$ for the chosen sum of translates, `finiteRightTranslateSum_series`
passes the scalar relation to the Eisenstein series by interchanging a
finite sum with the summable series over rational cosets.

For continuous inducing data, let the compact height coefficients of
profiles $f'$ and $f$ on the shifted line be related by the multiplier
$m(t)-c$. Then `compactHeightWavePacket_difference` identifies the packet
of $f'$ with the finite translate sum of the packet of $f$ minus $c$ times
that packet. The proof uses `integrable_compactHeightPacket_at` at each
translated argument and linearity of the integral. The result requires the
section identity on the line and does not assume an integrated Hecke action
on the space of packets.
