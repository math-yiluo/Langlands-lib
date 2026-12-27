# Normalization by the sum of ordinary unit integrals

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
II.1.5, pp. 194–196, uses the limit of a finite sum over intermediate
Levis to define the unshifted value. This construction treats the unit test
and the character trivial on the chosen centralizing subgroup. It separates
the input at general position from the resulting normalization.

For $L\le H$ write $V_R$ for the relative space of $R$ in the common
Levi diagram. With initial directions $x_i$, characters $\chi_i$ and
real factors $c_i$, `intervalSum` is
$$
  \sum_{L\le R\le H}
     \operatorname{onFlat}(V_R\cap V_L^\perp,x,
         \operatorname{weight}(\chi,c,a))\,J_R(a).
$$
The weights here are the signed moments of `BasisRestriction`. All
ordinary values are taken at the same shift.

`RootList.OnOrbit` requires a moving unit orbit with the two quotient
charts of `UnitDeformation.HasCharts`. Generically at each $R$ the input
$J_R(a)$ must be a `twistedUnitIntegral` on that same orbit and measure,
with the same character and discriminant data. `HeightOrbit.OrdinaryAt`
allows any family of intermediate heights with positive orthogonal
negatives and the prescribed projections, giving a weight invariant under
the specified centralizing subgroup. The family may depend on the shift.

The proof of `generic_eq` applies `projectedInvariance` with identical
initial heights and translation zero. Hence the ordinary weights agree
with those from `HeightOrbit.projected` pointwise, giving equality of the
integrals. Under the join law for the center spaces, `movingValues`
therefore applies with the scalar given by `limUnder` of the modified
integral.

For a nonarchimedean local field of characteristic zero, assume the
character list separates constants. `OnOrbit.normalization` uses
`MovingValues.pair` with the identity indexing and
`tendsto_unitIntegralPairs` to prove convergence of the displayed sum
to that scalar. Separation ensures that the filter of general positions
at one is nontrivial. Its limit is thus the same scalar, giving both
convergence and `MovingValues` with the normalization by the finite sum.
The theorem does not require an unshifted value as input. An independently
given distribution still has to use this normalization for the conclusion
to apply to its value.
