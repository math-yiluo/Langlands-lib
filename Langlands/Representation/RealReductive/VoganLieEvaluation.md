# Extending partial evaluations on the Cartan

`VoganLieResolution.PartialEvaluation` is an internal device for prescribing
values of extra polynomials alongside a central character. A relation between
polynomials and scalars must contain the constants, respect addition and
multiplication and allow only the value zero for the zero polynomial.
Subtracting two values for the same polynomial proves uniqueness. The domain
is then a subalgebra carrying a character.

`PartialEvaluation.exists_lift` assumes that the domain contains a subalgebra
over which the symmetric algebra is integral. The same integrality holds
over the domain by mapping coefficients of monic equations. The extension
theorem `SymmetricAlgebraCharacter.exists_lift_eq_of_isIntegral` realizes
every prescribed value simultaneously by evaluation at a linear form.

For a split Cartan, `exists_parameter_of_evaluation` assumes that the
relation assigns the given central character to the shifted Verma polynomials
of central elements. By the Harish-Chandra isomorphism these polynomials
exhaust the reflection invariants. Finiteness over those invariants supplies
integrality. The Verma congruences for the resulting evaluation give the
Harish-Chandra parameter, with Verma weight $\Lambda+\rho$ in the right ideal
convention. The companion lemma `zero_of_vermaCharacter` uses injectivity
of the isomorphism and separation of polynomials by evaluations to show
that the Verma characters for one positive system separate central elements.
