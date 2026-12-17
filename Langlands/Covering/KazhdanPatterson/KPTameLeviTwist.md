# Unramified twists of spherical Levi lines

At a tame finite place, `TameLeviLine.twist` twists the local representation
by the determinant character with uniformizer value $z$. The integral splitting
lies in the kernel, so the fixed space and distinguished nonzero vector stay
the same. The central character is multiplied by the restriction of the
determinant character. This preserves its value on the coefficient group,
which projects to the identity. The open kernel preserves admissibility,
and twisting preserves irreducibility.

`TameLeviLine.parameter` takes the local standard parameter with the chosen
Haar measure `Measure.haar`. The scaling theorem in `KPCoverParameterTwist`
gives `parameter_twist` with multiplier $z^n$ for a cover of degree $n$.
The block coefficient calculation of `KPLeviTameBlock` applies to this local
parameter directly. In particular `localCoefficient` requires no global
realization of the twisted line. `HasLeviEvaluation.localEulerPolynomial`
uses the product calculation of `KPLeviEulerProduct` with these local
coefficients.

Under `KPMezoAssumptionOne`, a continuous field identification with continuous
inverse between the two completions, and the standard generator hypotheses
for the blocks, `HasInducedLeviLine.twisted_eulerPolynomial` proves

$$
 P_u(X)=\prod_i P_{z_i^n s_i}(X).
$$

Here $s_i$ is the local parameter of the original line in block $i$. The
ambient parameter $u$ belongs to a spherical line surviving under a map to
normalized induction from a genuine metaplectic tensor product of the twisted
block representations. The proof passes from this map to a tensor presentation
and then to a product evaluation by the local induction and averaging results
of `KPLeviTameInduction` and `KPLeviTameTensor`. Substitution of the scaling
law in each factor yields the formula.
