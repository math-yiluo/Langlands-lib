# The coheight of jets with multiple contact

In the incidence argument of Ngô, *Le lemme fondamental pour les algèbres de Lie*, §§4.7.1 and 8.6.6, a nontransverse intersection should cost two conditions on a jet. `MovingJet.coheight_of_contact` proves this local bound for a squarefree polynomial equation over a perfect field of prime characteristic. It applies to any arc over an extension field and any truncation of length at least two. The polynomial is in the fibre coordinates with coefficients in the field over which the coheight is computed.

## Independence at low coheight

`independent_of_low` considers the kernel of evaluation on the jet coordinates. When the coheight is zero this prime is zero, so the coordinates are algebraically independent. At coheight one the prime is principal by unique factorization. Its generator must involve some variable, since a nonzero constant is a unit. Delete that variable. A polynomial in the remaining variables vanishing on the remaining tuple renames to a multiple of the generator. A nonzero multiple must still contain the deleted variable by additivity of the multiset of degrees. This contradiction proves algebraic independence of the remaining coordinates, giving `IndependentComplement`.

## Contact along an arc

`onArc` substitutes power series in the polynomial. `value_onArc` identifies its constant coefficient by composition of ring maps. `velocity_onArc` computes its linear coefficient as the differential at the constant tuple applied to the first coefficients. The proof uses polynomial induction, the product rule for partial derivatives and the convolution formula for the coefficient of degree one.

If the order of the substituted series is at least two, both coefficients vanish. Were the jet point of coheight less than two, the tuple of first and constant coefficients would inherit `IndependentComplement` by selecting those two blocks injectively. `Langlands.Endoscopy.Weighted.IndependentComplement.simple` rules out simultaneous vanishing for the squarefree equation. This gives the claimed coheight bound, including for an identically vanishing substitution. Applying it to a discriminant requires a suitable squarefree equation in the chosen chart.
