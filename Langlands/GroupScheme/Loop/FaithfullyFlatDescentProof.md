# Proof of faithfully flat descent for both loop functors

`Langlands.GroupScheme.Loop.descent` proves `FaithfullyFlatDescentStatement`.
For $A\to B$ faithfully flat, `Algebra.IsEffective.of_faithfullyFlat`
identifies the equalizer of the two inclusions into $B\otimes_A B$ with the
image of $A$. Apply this to each coefficient of a compatible series. For a
power series use `PowerSeries.mk` on the preimages. For a Laurent series,
injectivity forces every preimage of a zero coefficient to vanish. Thus the
support is contained in the original support, so the chosen coefficients
form a Hahn series indexed by the integers. Both series maps are injective
by coefficientwise injectivity.

To descend an affine group point, write it as a homomorphism from the
coordinate algebra using `Lie.pointCoordinates`. Naturality converts the
equalizer condition on points into equality after composing algebra maps.
Every coordinate value therefore belongs to the range of the series map.
Restrict the codomain to that range and compose with the inverse of the
algebra equivalence onto the range. The resulting point maps to the given
point, and equality of two lifts follows from injectivity on each coordinate.
