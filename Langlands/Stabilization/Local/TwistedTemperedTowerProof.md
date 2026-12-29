# Proof of simultaneous indexing for ordinary maps

`twistedTemperedTower` proves
[TwistedTemperedTowerStatement](TwistedTemperedTower.md).
The proof first equips the smooth space of a tempered presentation
with the norm and inner product of its invariant positive form. The
action and the twisting operator preserve that norm. The tempered
trace criterion gives descent to the compact orbital quotient.

Use `smallSpectrum` at each proper inclusion. For an index in the
image of the model's class map choose a presenting representation.
The model evaluates twists on the class, so the spectral input
identifies its whole trace family with the imaginary traces of
that representative. At parameter zero, `trace_zero` uses the
height multiplier formula with the constant multiplier one. Thus two
presentations of the same class agree on compact tests, hence on
the quotient.

For a fixed lower group send a presentation to the tuple of its
compact trace and all its upper model classes. Use the image of this
map as the common small index set. Projection onto each class image is
surjective. The preceding trace comparison identifies the trace of
any chosen representative with the first coordinate. The equality
of weighted families in the spectral input then gives the required
coefficient identities directly. `TemperedTower.tower` implements
this construction. `covers` gives the surjection and coefficient
identities, while `weight` identifies the whole weighted family at
each common index with one of the original families.

Finally the spectral support laws give a continuous dual projection
and identify the matching equation for each small spectrum with
its equations on compact height components. Use the single inclusion
comparison at this projection and the surjection from the common
index to recover exactly the equations of the character tower.
`realization` records this equivalence and the trace range for
the constructed tower.

The trace coordinate is essential at a maximal level, where the
product of upper class spaces has only one element. In every case,
surjectivity in `covers` gives one inclusion of the trace range.
For the other, a form agreeing with a presentation on compact tests
agrees on all compact classes because the quotient map is surjective.

More explicitly, for a strict pair the support laws turn the equations
for the small model into the matching condition `Matches`. To descend
from the common equations, lift each model index by `onto` and rewrite
its trace by `agree`. Conversely, specialize each model equation at
the projection of the common index and use the same trace identity.
`SpectrumComparisonStatement` supplies both existence and uniqueness
of rational phi and the equivalence between `Matches` and equality
with its compact restriction. This comparison and the tempered trace
criterion are hypotheses of the theorem.
