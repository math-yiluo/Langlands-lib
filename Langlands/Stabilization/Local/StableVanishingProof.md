# Induction for the stable chamber sum

The proof of `stableVanishing` implements the restriction argument of
Mœglin–Waldspurger, vol. 2, VIII.2.4, p. 960 using the analytic step of
VIII.1.8. It proves the pole bound and vanishing together by induction on
the dimension used in [StableTheta](StableTheta.md).

For a sublist of factors the larger denominator equals the smaller one
times a regular function. Induct on the sublist relation. An extra factor
contributes a monomial minus a constant to this regular multiplier, and a
shared factor leaves it unchanged. Thus a numerator for a smaller term
can be multiplied up to the common denominator. The regular subalgebra is
closed under scalar multiples, subtraction and finite sums, so the full
subtraction has the asserted pole bound.

For the vanishing assertion apply `subtract_apply` and linearity of the
spectral map. Absorb each coefficient $i_{\tilde M}$ into the smaller
spectral function. The chamber sum scales by that scalar by pulling a
constant through each integral and then the finite sum. For any specified
deep shifts, the chamber sum of the ordinary input is zero, so its support
is finite and its exponential polynomial is zero. These are precisely the
hypotheses on the correction in `Schwartz.VanishingStepStatement` with
$C=0$. The induction hypothesis supplies the vanishing required for the
smaller functions after rewriting the weights by restriction. The analytic
step gives the desired zero on the specified shifts.
