# Proof of descent from complementary product tests

For fixed $f$, `PureDescent.extendProduct` makes insertion of the
complementary factor into the symmetric test a linear map. Its composite
with $A$ and the scalar multiple $l(f)b$ agree on the displayed family.
`LinearMap.eqOn_span'` gives equality on its span. Both sides are
continuous by the stated hypotheses, so equality holds on the closure,
which contains every complementary test.

`pureDescent` applies this argument to the regular witness, when present,
and to the translated based element for each nonempty elliptic fibre. The
resulting unrestricted products give the two inputs of `FibreDescent.Descent`.
The proof applies `fibreDescent` with `fixedTorus_translation` and
`parameterImage`, retaining the same geometric data and the same fibres.
