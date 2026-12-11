# Central differentiation on a compact Cartan slice

Suppose a compactly supported smooth function is conjugation invariant near a
regular compact Cartan element \(b\) and has a finite geometric exponential
expansion along \(b\exp y\). For a term with exponent \(\nu-\rho_\Delta\),
`CompactCartanSliceBasis.rightEnvelopingEvaluation_mul_prod_negativeFactors`
computes its contribution to the right central derivative at \(b\). After
multiplying by the product of negative root factors at \(b\), the contribution
is the term's numerator coefficient times the compact Cartan infinitesimal
character at \(\nu\) evaluated on the central element.

`CompactCartanSliceBasis.negativeRootFactorProduct` is the denominator
\(\prod_i (1-a_i)\) at \(b\), with \(i\) ranging over the negative root
basis and \(a_i\) the adjoint eigenvalue at \(b\). Each geometric term has
this denominator at the origin of the slice.

The proof uses the complexified tangent Cartan in the exponential chart and
the right radial evaluation for geometric exponential expansions. It
identifies the resulting Verma central character with the compact Cartan
central character and cancels the common denominator at \(y=0\), where every
factor is nonzero by regularity. This computes the central action used in
Knapp, *Representation Theory of Semisimple Groups* (1986), Proposition
10.44 (b), printed pp. 379–381.
