# Twisted Euler trace in the GL coordinates of a packet

`AubertFamily.euler` evaluates a twisted trace diagram through degree $k$
on the GL test chart of the packet. The topological group isomorphism $e$
maps the group of the complex to the GL group of the chart. A test function
is pulled back along $e$ and the Haar measure of the chart is pushed forward
along $e^{-1}$. This convention fixes the scale of the comparison in the
twisted GL step of AGIKMS §§4.1 and 5.4.

`normalized_euler` assumes that the diagram resolves the actual representation
of the chart pulled back along $e$. The terminal operator must intertwine the
corresponding twist. On one lift of a nonzero quotient vector its image must
agree with the chart extension times $(-1)^k$ and the parameter sign.

Irreducibility and admissibility transport along $e$. The extension on the
chart then satisfies the required intertwining identity on the group of the
complex. `TraceDiagram.alternating_signed` gives the alternating trace as the
parameter sign times the twisted trace of this extension. The change of
variables theorem `BaseChange.twistedDistribution_comp_equiv`, applied to
$e^{-1}$, identifies the latter trace with `extendedTheta` on the given test.
The parameter sign squares to one, which gives `Normalized` in its stated
direction.
