# Descent to the fixed central character

Arthur, *A stable trace formula III. Proof of the main theorems*, §3,
pp. 27–29, uses geometric distributions of a fixed central character
in (3.1). This module gives a criterion for descent to the image
`characterGeom E` defined by evaluation on compact tests modulo the centre.
It applies to a linear functional $W$ on source distributions satisfying
`TwistInvariant` on each semisimple fibre. This law is assumed on all
distributions supported on one fibre, even when the conclusion is
restricted to stable arguments.

For finitely many points choose a central element $a_i$ for each point
that takes its parameter height to the chosen section. The height used
here is the one assigned by `SourceHeight` to the parameter. The range
definition of `HeightImage` and the covering property of a section give
these shifts.

`TwistInvariant.average` uses `interpolate` from
`LocalCharacterInterpolation` on the translates $z a_i$ where $z$
runs over the compact kernel of the central height. A compact test
representing the resulting class has only finitely many distinct
character twists by this kernel. Average those twists with equal
weights. By `twistClass_mul` each summand still satisfies all the
prescribed equalities at $a_i$, and the average is fixed by the twists
of height zero.

`finite_fibres` extends the average from the section to a test compact
modulo the centre, using `centralCompact_extension`. The identity
`twist_cut` transports the cut at the translated height back to the
original height. The character factors cancel by `translate_height`.
Each distribution supported on the fibre sees exactly that height by
`restrictHeight_at`.

For a geometric argument $\delta$, apply this construction to its finite
parameter support. `representative` proves that a single compact central
test gives the value $W(\delta)$ on the projection of $\delta$. The proof
adds the singleton identities by induction on the sum of the subspaces
of supported distributions, keeping finite height support at each step.
Empty fibres contribute zero. The test can depend on $\delta$. This
suffices for the kernel inclusion `ker_le`, hence for the linear
functional `TwistInvariant.descend` on the projection image.
`descend_project` computes it on any lift.
