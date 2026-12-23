# The ambient connected centralizer at an integral twist

Waldspurger, *À propos du lemme fondamental pondéré tordu*, §4.3,
p. 142 and §5.4, pp. 153–155, uses the hyperspecial intersections in
the connected centralizers of the torsion part. `AmbientTwist` gives
the compatibility needed to perform this construction in coordinates.
The rational Levi map factors through the ambient chart, the origins
correspond, and the integral Levi model and its algebraic automorphism
are those of the diagram.

Take an `IntegralTwistRow` and a `DiagramIntegralTwist` at the same
twist. `adjoint` identifies their automorphisms on the Levi. It tests
equality on geometric points of the smooth group, where left translation
of the origin composes its adjoint action with inner conjugation by
the rational Levi coordinate. `origin_eq` compares the resulting
torsion points. `exists_point` pulls the realization back along the
chart, uses the prime-to-residue-characteristic order from the Jordan
decomposition, and chooses a smooth representative of the ambient
fixed subgroup.

For any such `CentralizerPoint` with the specified Levi automorphism,
`exists_models` applies `diagramCentralizerModels` to the connected
fixed subgroup and intersected model already attached to the twist.
`Models` records the resulting torus, inclusions and simultaneous
integral intersections. The square gives `factor` on rational points.
In particular the map through the neutral Levi centralizer factors
through the ambient connected centralizer. These constructions assume
the compatible ambient chart and leave the choice of a smaller Levi open.
