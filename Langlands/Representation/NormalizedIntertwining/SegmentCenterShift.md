# A common determinant twist of the inducing parameters

In the centered segment construction of Mœglin and Waldspurger, *Le spectre
résiduel de GL(n)*, Annales scientifiques de l'École Normale Supérieure 22
(1989), §I.8 and §I.11, moving a segment center adds the same complex number
to every inducing parameter in that segment. The induced representation at
the new parameters is the ambient determinant twist of the original.

`inducedCenterShiftEquiv` extends the compact restriction at the new
parameters using the Iwasawa decomposition. The ratio of the two inducing
actions is the product of the common determinant power over the diagonal
blocks. The determinant of a block upper triangular matrix is the product of
those determinants, and the determinant power is trivial on the integral
maximal compact subgroup. Thus the extended function is the product of the
old function with the ambient character, as `inducedEval_centerShift` shows.
Right translation gives the intertwining law for the ambient twist, and
`compactRestriction_centerShift` identifies the compact restrictions.

`IsIntertwiningIntegral.centerShift` compares the weak integrals on each
representative of the integration quotient. The unipotent radical has
determinant one and the signed Weyl representative belongs to the integral
maximal compact subgroup. These two facts leave the same ambient character
factor at the evaluation point on each side. The inducing action on the
embedded Levi changes by an open-kernel character, which preserves the
smooth linear functionals used in the weak integral.

`RationalFamily.centerShift` pulls back the denominator and compact-chart
numerator along the affine translation \(t \mapsto t-c\). Its intertwining
numerator is the transported numerator at \(t-c\). This gives a common shift
of full unnormalized presentations because the convergence chamber depends
on the differences \(t_i-t_j\) and the weak integral respects the common
shift. The normalizing numerator and denominator also depend only on
these differences. Therefore the same construction takes normalized
presentations to normalized presentations, and transports their values at
every regular parameter.
