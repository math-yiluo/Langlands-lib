# Localization of a pair module along a weight line

`WeightDenominator` describes an element $Y$ with nilpotent adjoint action
and a continuous character $\chi$ such that $\chi(k)\operatorname{Ad}(k)Y=Y$.
The tangent condition specifies its derivative by $[Y,a]=d\chi(a)Y$ along
the curves of the pair. These are precisely the compatibility conditions
used here to act on fractions by powers of $Y$.

On the localization of a pair module, the group acts on the numerator
at denominator exponent $n$ with the extra factor $\chi(k)^n$. Each orbit
therefore spans a subspace of the image of the original finite orbit span.
Continuity follows from the scalar formula. Differentiating one inverse
shift at a time gives the action from `VoganLocalizedAction`, and induction
on the denominator exponent and adjoint nilpotence proves equivariance.
The resulting `localized` module receives the canonical intertwiner and
$Y$ acts invertibly on it.
