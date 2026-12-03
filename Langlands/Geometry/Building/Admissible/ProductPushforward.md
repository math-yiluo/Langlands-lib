# Root-datum valuations under the second projection

For the second torus projection \(p_2\), the pushed-forward root function
at a character \(b\) takes \(u\) to \(\varphi_{b\circ p_2}(1,u)\).
`productPushforward_vadd` and `productPushforward_smul` compare
translations and normalizer actions using the cocharacter and conjugation
formulas for the product torus.

The second-factor inclusion identifies root groups and filtration subsets
with those of the corresponding pulled-back roots. This identification
transfers the value and subgroup conditions of V 0–V 1. The lifted
reflection gives the constant valuation difference required by V 2.
Injectivity of the inclusion and the filtration image formula transfer
the commutator inclusion V 3. Pullback of characters respects positive
integral combinations and reflects negative rays by restriction to the
second torus. The same root group identification handles double roots,
and the lift of the normalizer handles the opposite root formula.
Together these prove V 0–V 5 in
`isRootDatumValuation_productPushforward`.

The split-torus compatibility formula follows by evaluating the
pulled-back character at \((1,s)\). This transfers the split-torus part of
V 6. All these conditions come from Kaletha–Prasad, *Bruhat–Tits Theory:
A New Approach* (2023), Definition 6.1.2, printed p. 199. They implement
the second projection on valuations for the product apartment in
Lemma 14.0.4, printed pp. 491–492.
