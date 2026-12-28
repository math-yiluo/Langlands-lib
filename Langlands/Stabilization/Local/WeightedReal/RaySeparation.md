# Character separation for real orbital jets

In Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, V.2.1, p. 497, the proof of (6) uses affine characters and (8)
to recover each summand of a geometric distribution split according to
its image modulo the derived group. `RaySeparationStatement` isolates
this step for distributions given by finite expansions in orbital Taylor
coefficients.

Fix an `ArchOrbital` system \(A\) and continuous complex linear operators
\(T_i\) on its quotient \(Q\). Assume that evaluation at each regular
coordinate \(p\) after applying \(T_i\) is evaluation times \(b_i(p)\).
`HasRayValuesAt b μ R` requires that for every \(i\), the restriction
of \(b_i\) to the points of the ray \(R\) agree near zero on the positive
side with a function smooth at zero with value \(\mu(i)\).
`rayWeightSpace A b μ` is the complex span in the continuous dual of
the functionals `R.read n` for all such rays and all orders \(n\).

Let \(M\) be any complex submodule of the continuous dual preserved by
precomposition with each \(T_i\). For a finite set of indices \(j\)
take \(\delta_j\) in the space of weight \(\mu_j\), with the functions
\(\mu_j\) pairwise distinct on this index set. The statement says that
\(\sum_j \delta_j\) belongs to \(M\) if and only if every \(\delta_j\)
belongs to \(M\).

The use of jets accounts for transverse derivatives. Support over one
point alone does not imply that a distribution is an eigenvector of a
multiplier. Multiplication by a function vanishing at the endpoint lowers
the order needed to read a Taylor coefficient, so generalized eigenspaces
are appropriate. The statement assumes the expansions and the separation
of their joint values. It does not construct affine characters, establish
an expansion theorem, or identify \(M\) with the transfer-orbital space.
