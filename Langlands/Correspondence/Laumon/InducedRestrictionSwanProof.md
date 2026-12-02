# Swan conductor of the restriction of a finite-index induction

`inducedRestrictionSwan` proves `InducedRestrictionSwanStatement`. The
Swan conductor of the restricted induction equals the sum of the Swan
conductors of the Mackey summands, with the subgroup and conjugation
homomorphism in each summand as specified in the statement.

The proof uses `restrictInduceEquiv`, the double-coset equivalence in the
function model for Serre, *Linear Representations of Finite Groups*,
§7.3, Proposition 22, printed pp. 58–59. The restricted induction is
continuous by `HenniartLadicInduction`, since the inducing homomorphism
is an open embedding and the restriction homomorphism is continuous.
`HenniartLadicInductionModel` shows it is defined over a finite extension
of `ℚ_ℓ` by using copies of the given basis in coset coordinates and then
keeping the resulting basis under restriction.

The theorem `slopesExact` supplies finite slope support for the
restricted induction. The equivalence carries each of its slope
subspaces onto the corresponding subspace of the direct sum, so the
direct sum also has finite slope support. Finally,
`ladicSwan_eq_of_equiv` and `ladicSwan_directSum` compute the conductor
as the sum of the conductors of the component representations. This
uses the finite weighted sum defining the Swan conductor in Laumon,
*Transformation de Fourier, constantes d'équations fonctionnelles
et conjecture de Weil* (1987), (2.1.2.5), printed p. 152.
