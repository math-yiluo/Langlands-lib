# The full local Picard orbit under smooth local conjugacy

Consider a Springer datum for a group over a power series disc. Suppose that
any two points of its field space are locally conjugate on smooth
neighbourhoods of every point of the test scheme, as in `FieldConjugacy`.
Then every section of a framed torsor admits an fppf local frame in which its
value is the reference section. In particular this gives `LocalFrames`.

For the proof, work over the total space of the torsor, where the identity map
is a tautological point. Locally conjugate the value at this point to the
reference value. Regard each resulting neighbourhood as a scheme over the
test disc and use the base change adjunction to lift the conjugating element.
Equivariance shows that the translated tautological point is a reference
frame. The coproduct of the neighbourhoods is faithfully flat and locally of
finite presentation over the test disc. The frame equations on the summands
therefore give a frame on this single cover.

Now suppose the regular open is the whole field space. Assume the hypotheses
of the regular orbit theorem in `SpringerRegularOrbit`, including a smooth
commutative affine centralizer representing the stabilizer of the reference
section. The reference orbit lies in the regular open and the inclusion of
the regular locus in the full Springer fibre is bijective. With the local
frames above and the frame torsor theorem, `regularOrbit_bijective` gives the
equivalence `CentralizerFamily.fullOrbit` from the local Picard points to the
full fibre on every test algebra. The orbit map sends the identity to the
trivial modification and carries multiplication to the Picard action by
equivariance of the regular inclusion.
