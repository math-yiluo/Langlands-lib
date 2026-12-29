# Central character values in a twisted cameral chart

`Langlands.Ngo.TwistedCentralEvaluationStatement` concerns a twisted
Kostant pair in good characteristic and an evaluation satisfying
`IsCameralEvaluation`. Pull the centralizer back along a parameter $c$
and identify it with a cameral torus by an isomorphism satisfying
`MatchesTorus`. Over a field point $b$ of the base of $c$, fix a
trivialization of the outer torsor, a cameral lift and a lattice chart
for these choices.

For any section $y$ over $b$, every rational character value in this chart
is the cameral evaluation of the projected section in the chosen frame,
transported from global units of the spectrum to field units.
Suppose the composite to $\operatorname{Spec} k$ agrees with the given
field algebra structure and the underlying group element in the split
frame is the image of a pinned torus point $t$ whose image is central.
Then the value at the transported character $e(m)$ is $m(t)$ for every
pinned character $m$. Every root evaluates to one.

This internal calculation supplies the character values used to test
central representatives in the component comparison of Ngô §3.9.
The existence of representatives meeting each component is separate.
