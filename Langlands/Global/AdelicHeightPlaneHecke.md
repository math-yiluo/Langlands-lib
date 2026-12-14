# Finite sums of right translates on height packets in arbitrary dimension

For a linear parameter map $e$ and real shift $\sigma$,
`IsIwasawaCompact.HasHeightPlaneMajorant` requires a summable majorant for
the norms of the defining Eisenstein summands at $e(\sigma)$, uniform on
each compact set of adelic points. The contour uses imaginary parts
$2\pi e(t)$ in the same real coordinates.

`compactHeightWavePacket_difference_plane` extends the finite translate
calculation of `AdelicCompactHeightWavePacketHecke` to any finite number of
height coordinates. Suppose that at every frequency a fixed weighted sum of
right translates acts on the twisted section by $m(t)$. If two profiles
have spectral coefficients related by $b'(t)=(m(t)-c)b(t)$ and the first
profile is smooth and compactly supported, the second wave packet is the
same weighted sum of translates of the first packet minus $c$ times that
packet.

Imaginary twists have norm one, so the majorant also proves summability
on the shifted contour. Summing the section identity over rational
cosets gives the identity on the series. The majorant supplies continuity
and a uniform bound in frequency at each fixed group point. Together with
the integrability in `mellinWeightedSection_compactHeight`, these imply
integrability of each translated packet integrand. Moving the finite sum
and the subtraction inside the integral now gives the result pointwise.
