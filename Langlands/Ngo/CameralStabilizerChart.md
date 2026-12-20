# The stabilizer of the Kostant section in a frame

`ToralTwist.KostantPair.stabilizerEquiv` identifies the points of the
descended Kostant centralizer on a framed affine test with points of the
split regular centralizer. This is an auxiliary calculation for the
local description used in the cameral comparison of Ngô, *Le lemme
fondamental pour les algèbres de Lie*, Publ. Math. IHÉS **111** (2010),
Lemma 2.4.4 and Proposition 2.4.7, pp. 35–37.

Fix a test $T$ over the base, a frame $s$ and a parameter $c$ in the
twisted quotient. Write $b$ for the parameter obtained by applying the
inverse of `splitBaseFrame` to $c$. The algebra `splitTest` consists of
the global functions on $T$ with the algebra structure over the toral
invariants induced by $b$.

The proof first compares stabilizers on $T$ itself. By
`Cameral.Fibre.exists_iff`, a split group element lifts to a point of
the split centralizer over $b$ exactly when it fixes the value of the
Kostant section there. `section_frame` identifies this value in the Lie
frame with the descended section at $c$. By `splitLieFrame_adjoint`,
the fixed-point equation is equivalent to its twisted counterpart.
The two forgetful homomorphisms are injective by
`Cameral.Fibre.point_injective`, since the Lie schemes are separated
over their bases. Consequently each element of one stabilizer has a
unique corresponding element of the other. Injectivity also proves
that the resulting bijection preserves multiplication.

For affine $T$, its canonical isomorphism with the spectrum of its
global functions respects the parameter $b$ by naturality of
`toSpecΓ`. Transporting the split points along that isomorphism gives
the stated equivalence. `stabilizerEquiv_spec` records the formula
after inclusion in the split group and projection from the pullback.
On arbitrary tests, `groupElement_natural` follows directly from
`Cameral.Fibre.point_natural`.
