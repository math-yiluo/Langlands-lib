# Adjoint maps of logarithmic pairings

This gives a cochain proof of the naturality used in comparing the
torus pairings in Mœglin–Waldspurger I.6.3(13), including the maps
between [enlargements](DiagramReduction.md).

Let $g:X\to X'$ be a map on geometric complexes and $f:Y'\to Y$
a map in the reverse direction on dual complexes. `TorusLogCup.Adjoint`
requires a lift of $f$ to a map of logarithm complexes commuting with
the two exponentials, and adjointness of evaluation on each of the two
period groups. In degree one on periods this pairs against geometric
cochains, and in degree zero it pairs against geometric points.

The lift transports any logarithm of a dual cycle $z$ to a logarithm
of $f_*z$. Commutation with the differential and the actions transports
both boundary components. Adjointness of evaluation and equivariance
of $g$ now identify the evaluated two-cochains term by term in
`Adjoint.cup`. Consequently, using surjective exponentials and the
same invariant on second cohomology, `Adjoint.natural` proves
$$\langle x,f_*z\rangle=\langle g_*x,z\rangle$$
for all cycles, by the [logarithmic cup formula](TorusLogCup.md).

`pullPairing` allows different acting groups for the geometric and dual
variables by pulling the geometric cochain back along a homomorphism,
for instance from the Weil group to the Galois group. `onCycles` also
allows the pairing to be computed with the regularity tests dropped on
both inputs. Pullback preserves the cycle equations, multiplication and
boundaries. The original regularity tests are retained in the resulting
pairing laws. `pull_natural` and `onCycles_natural` transfer adjointness
along these constructions.
