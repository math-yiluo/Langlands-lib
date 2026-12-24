# From global parameters to the coefficient theorems

The propositions below are predicates on a fixed coefficient system
over a number field \(F\) at the finite set of places \(V\), in the
distribution and measure coordinates of `GeometricCoefficients`.
They refer to Mœglin–Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 2.

* `System.VI52Statement` requires stability of \(SA(V,O)\) for
  every quasi-split inner occurrence and every semisimple stable
  class at \(V\), together with `System.HyperspecialStatement`,
  the separate condition VI.5.2(1) on p. 694.
* `System.VI54Statement` asserts \(A^{\mathcal E}(V,O,\omega)
  = A(V,O,\omega)\) for all occurrences and all such classes
  (VI.5.4, p. 696).
* `System.Parameters.VII110iStatement` and `VII110iiStatement`
  give the equality and the stability with hyperspecial
  independence, respectively, at every global parameter, as in
  VII.1.10(i) and (ii), p. 769.

Stability means vanishing on the kernel of the stable quotient of
tests. For hyperspecial independence the system indexes the permitted
choices being compared. An application to all choices must include
all those choices in the system and use common test coordinates.
The assertion compares two occurrences of the same triplet at the
same class or parameter. Heterogeneous equality transports these
objects and distributions across the equal underlying types.

`Input.levelSet` takes the left translate orbit \(K_v\tilde k_v\)
of the chosen origin. `AdjointConjugate` implements conjugacy by
\(G_{\rm AD}(F_v)\) on such spaces in the inner case. A lift \(g\)
over the algebraic closure represents a rational adjoint point
precisely when \(g\sigma(g)^{-1}\) is central for every \(\sigma\).
Central changes of lift act trivially since the twisting automorphism
is geometrically inner. The equality of images compares the entire
twisted cosets, independently of their chosen origins.

`System.Parameters.ParameterReductionStatement` isolates the use of
VII.1.12 in VII.3.4 (p. 791) and VII.3.5 (p. 793). Assume all three
finite localization identities. Assume also, for the stability and
level comparison, that changing hyperspecial spaces leaves the
parameter coordinates and the localization fibres fixed.
Then VII.1.10(ii) implies VI.5.2, and VII.1.10(i) implies VI.5.4.
The last conclusion gives VI.5.4 at a single class if VII.1.10(i)
holds on its fibre. This form allows the exclusion of exceptional
parameters in VII.3.5 without asserting a result at those parameters.
