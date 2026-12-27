# Propagating chamber values across simple walls

Mœglin–Waldspurger, vol. 1, I.5.2, proof of (3), pp. 122–123, use
independence of the infinitesimal expansion of (4) from the component of
the regular set, under local cuspidality. `Walls.propagate` gives an
auxiliary geometric argument for this step. It reduces equality over all
chambers to equality at single walls. The latter equality needs separate
analytic input.

`Walls V` describes finitely many nonzero real continuous linear forms
on a real normed space, any two different indices giving linearly
independent forms. Thus each hyperplane through zero occurs just once.
A regular point avoids all the hyperplanes and a simple point belongs to
exactly one. The sign of a point records the indices of strictly positive
forms. A sector consists of the regular points having a specified sign.
`Meet c d` means that the closures of the two sectors share a simple point.

Take $V$ finite dimensional and assign to each sign a value in a real
normed space. Suppose that the values agree whenever `Meet` holds.
Then the values at any two regular points agree. Empty sectors impose
no condition and the conclusion concerns only signs that occur.

To prove this, write the regular set as the finite union of sectors.
It is dense, so each point belongs to at least one sector closure.
Near a simple point all sectors whose closures miss the point can be
excluded at once. The remaining sectors all have the same value by
hypothesis. This gives a limit through the regular set. There the sign
is locally constant, so the derivative of the value function is zero.
The hyperplane criterion in `Langlands.Analysis.GenericSegmentSmoothExtension`
gives density of pairs of endpoints whose segment is generic by excluding
simultaneous zeros of distinct forms. Its mean value estimate with
bound zero now proves the result.
