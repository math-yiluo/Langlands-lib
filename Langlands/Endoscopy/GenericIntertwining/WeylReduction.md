# Induced steps in an ordered Weyl factorization

AGIKMS, *Local intertwining relations and co-tempered A-packets of
classical groups*, arXiv:2410.13504v3, §2.3, factors the Weyl integral and
local coefficient and reduces the individual factors to larger Levi
subgroups. `WeylReduction` implements the induction argument on a given
finite nonempty decomposition. It keeps track of two operators with the
same source and target, the direct Weyl integral and the composite built
from inner integrals. Their equality is a conclusion.

* `inner` uses two refinements of a common outer parabolic and a lift
  in a compact subgroup of its Levi. It requires the inner integral at the
  identity for every inner section, with the measure transported by
  the quotient homeomorphism, and the ambient integral on all sections.
  The compactness, closedness and target radical hypotheses are those of
  `Refinement.eq_induce_of_hasWeylIntegral`. Both ambient Whittaker
  functionals have outer Jacquet formulas over the same cell. The inner
  functionals satisfy the coefficient equation on the inner operator.
  This gives a singleton list of coefficients.
* `mul` concatenates the lists for two consecutive lifts. It requires the
  three integral formulas, a measure-preserving quotient chart and a
  central discrepancy of representatives as in `LiftProduct.eq_comp`.
  The intermediate Whittaker functional is shared. The second factor
  uses the final functional pulled back by the equivalence `align` on
  inducing data, induced pointwise to the target sections.

`WeylReduction.comparison` proceeds by induction. At a leaf it identifies
the direct operator with induction of the inner operator, including the
half-modulus calculation for the compact lift. It then applies
`Refinement.localCoefficient_induce`. At a product it uses the convergent
integral composition and the two induction hypotheses. `List.prod_append`
and `LiftProduct.coefficient_comp` give
$$
\left(\prod_i C_i\right)\Omega_w(J_w f)=\Omega(f).
$$
`Lift.HasReduction` quantifies over the composite operator, retaining
the direct operator, both functionals and the ordered list.

`Lift.comparison_of_reduction` applies this result in a punctured
neighborhood of a starting parameter. A fixed list of indices selects
meromorphic step coefficients. The product is meromorphic by induction
on the list. These results give the coefficient fields of
`Lift.Comparison` from §2.1. The meromorphic scalar tests of the direct
operator on flat sections, its normalization near zero and regularity of
the normalized tests at zero are separate hypotheses.

The construction allows general inner steps. Applying it to the maximal
decomposition of §2.3 requires the group-specific decomposition, maximality
of the inner parabolics, compatibility of the measures, the integral
formulas, and the inner functional identities. It does not determine the
normalizing scalar or prove the tempered specialization by itself.
