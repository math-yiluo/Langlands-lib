# The radial equations on a regular Cartan chamber

In the chart \(x\mapsto b\chi(x)\), let \(a_i\) be the initial adjoint
eigenvalues and \(\alpha_i\) the root forms in the slice coordinates. The
denominator in these coordinates is
\[
D(x)=e^{\rho(x)}\prod_{\alpha_i<0}(1-a_i e^{\alpha_i(x)}).
\]
The ordering of the roots is induced by the regular element in the sorted
weight basis. At a point \(x\), recentering changes the eigenvalues to
\(a_i e^{\alpha_i(x)}\). The translated denominator is the denominator for
those eigenvalues times \(e^{\rho(x)}\). Recentring also intertwines
constant-coefficient differentiation. These two identities extend the
base-point formula in `CartanRadialPart` to any regular point of the chart.

`exists_sum_exp_of_cartanRadialEquations` takes local smooth conjugation-invariant
representatives with prescribed right central eigenvalues. The radial formula
makes the normalized function \(D\Theta\) a smooth section satisfying the
pointwise symbol equations. If the central symbols cover the invariants for
the given finite action, equality of evaluations makes these equations
eigenvector equalities in the section module. The regular orbit expansion
then gives the sum of exponentials on the open preconnected chamber.

The normalization and the use of constant-coefficient equations follow the
radial-equation method of Harish-Chandra, *Discrete series for semisimple
Lie groups I* (1965), §12. The proof here transports the group-slice identity
and uses the compatible smooth germs to apply the chamber expansion.
