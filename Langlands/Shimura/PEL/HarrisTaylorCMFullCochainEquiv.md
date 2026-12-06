# Relative cochains and translated-cover forms

The maps `cmHarrisFullCochainSection` and `cmHarrisFullOriginCochain` are
inverse in each degree. For a global form, every tuple of tangent vectors at
a ball point is the image of model Lie vectors in a norm-one tangent frame.
The evaluation formula for cochain descent in this frame agrees with origin
evaluation in the translated frame. The section change-of-frame formula
identifies that origin value with the original form at the given ball point.

For a relative cochain, twisted tensor evaluations at all frames and finite
points detect equality on included real norm-one Lie tuples. Evaluating the
descended form at the identity frame recovers these values. Extension from
the norm-one real form gives equality on complex norm-one Lie tuples.
The difference between any complex Lie element and its included projection
belongs to the split scalar line in the stabilizer Lie algebra. Horizontality
therefore lets us replace the arguments of a relative cochain by their
projections one at a time.

`cmHarrisFullCochainEquiv` uses these inverse identities to give the complex
linear equivalence in each degree. Together with the differential identity
for cochain descent, this implements the relative cochain and differential
form comparison of Borel and Wallach, *Continuous Cohomology, Discrete
Subgroups, and Representations of Reductive Groups*, second edition,
Chapter VII, §§2.2, 2.5 and 2.7, for this fixed-level translated cover.
