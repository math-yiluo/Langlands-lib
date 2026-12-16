# Imaginary parameters on the derived algebra

`ImaginaryOnDerived` requires zero real part on every element of the given
Cartan that belongs to the derived algebra and has only real adjoint weights.
It leaves the restriction to the center free.

`ImaginaryOnDerived.transfer` proves this condition is independent of the
choice of parameter and split Cartan for a fixed central character. The
Verma congruence `sub_mem_vermaIdeal_parameter` identifies the character
with `highestWeightParameterCharacter`. The common Cartan identification in
`JacquetWeightTransport` supplies a Lie automorphism carrying one Cartan to
the other and identifying the parameters by pullback. Such an automorphism
preserves the derived algebra. Transport of a weight basis preserves all
values of its weights on the corresponding element.

In `real_shift_zero` a representation has this central character. Assume
that the covariance algebra contains a real grading element $X$ in the
derived algebra and all its negative eigenspaces, with covariance functional
$\chi$ zero on these eigenspaces. Nonzero cohomology supplies a parameter
on the split Cartan containing $X$ by `parameter_of_negative`. The transfer
then gives $\operatorname{Re}\chi(X)+\operatorname{Re}\rho_X(X)=0$. This is
an internal consequence of the real grading constraint and the Cartan
identification.
