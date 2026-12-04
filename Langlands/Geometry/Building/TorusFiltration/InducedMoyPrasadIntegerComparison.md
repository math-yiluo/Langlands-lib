# Agreement in a multiplicative Weil presentation

`InducedTorusShallow.minimalCongruentMoyPrasad_eq_ofWeil` compares the
integer-shift and induced coefficient homomorphisms in a fixed Weil
presentation of an induced torus over the maximal unramified field.
The depth range is `1 ≤ r ≤ s ≤ r + ⌊r⌋`, which also gives `s ≤ 2r`.
Both maps are on the minimal congruent point and Lie quotients.

Write `q = r - ⌊r⌋` and use the Weil depth model at `q`. Its first
congruence subgroup is the depth-`q+1` model's point group, which lies
at positive depth even when `q = 0`. Additivity of congruence levels
then identifies all positive congruence subgroups with the corresponding
minimal congruent terms. Lemma A.5.13(4) gives the corresponding positive
Lie-lattice powers. At depth zero, the integral points of the Weil model
map into the bounded character kernel of the induced torus. This is the
point inclusion needed for the identity morphism of generic fibres to
extend to the chosen minimal congruent model.

The tangent whose coefficient is the point's difference from one belongs
to the Lie lattice at depth `r`. The proof writes it as an integral tangent
in the model at `q` multiplied by a generator of the level-`⌊r⌋` ideal.
`WeilCongruence.congruenceLieEvaluation` computes its actual
congruence–Lie class in the pair algebra. The identity model morphism
carries the computed class to the integer approximation of the minimal
congruent comparison, and the projection to depth `s` gives the same class
as the induced coefficient formula.

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023), Proposition
B.10.16, printed pp. 694–695, compares its construction to Proposition
B.6.9, printed pp. 673–675, by reducing the induced case to the multiplicative
group through restriction of scalars. The proof here computes directly
in the corresponding Weil pair model using Example A.5.21 and Proposition
A.5.19(3), printed pp. 642–643.

The coefficient of the model lies in the depth ideal by `uniformizer_pow_mem_depthIdeal`. The identification of the integral model is `depthModel_eq`. [Depth ideals](InducedDepthPairs.md) and [Lie coordinates](InducedDepthMoyPrasad.md).
