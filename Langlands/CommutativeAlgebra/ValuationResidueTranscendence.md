# Transcendence degree under valuation restriction

`ValuationResidueTranscendenceStatement` bounds the transcendence degree of
the residue field extension for a valuation ring in a field extension and
its restriction to the smaller field. The bound is the transcendence
degree of the original field extension.

Take lifts of a transcendence basis of the residue field extension.
If a nonzero multivariate polynomial over the smaller field vanished
at the lifts, divide it by a coefficient of largest valuation. The
resulting coefficients are in the restricted valuation ring and one
coefficient is one. Reduction then gives a nonzero polynomial
relation on the residue basis, a contradiction.

This is the residue transcendence degree inequality used to restrict
a divisorial valuation along a dominant morphism. [Milne, *A Proof of
the Barsotti–Chevalley Theorem on Algebraic Groups*, §4, Lemma 4.4](https://arxiv.org/abs/1311.6060v2).
