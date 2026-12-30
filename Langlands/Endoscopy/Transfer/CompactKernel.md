# Ordinary Lie kernels with prescribed compact subgroup masses

`CompactKernelStatement` is an internal normalization result for passage
from group orbital integrals to Lie algebra orbital integrals. Its analytic
premise is [the Lie kernel existence theorem](../LieKernel/Existence.md),
`LieKernel.KernelExistenceStatement`, for coherent measures. The ordinary
context on connected reductive groups $G,S,H$ over a characteristic-zero
nonarchimedean local field must carry roots and coroots as specified by
`OrdinaryContext.CarriesRoots`. Fix an algebraic closure, an additive
character as in `UnitaryAdditiveCharacter`, and arbitrary ambient Haar
measures on the three groups of rational points.

For a regular semisimple $x$ let $T_x$ be its rational stabilizer and
$J_x$ the largest compact subgroup of $T_x$. A `TorusMass` specifies
positive numbers $r(x)$ on this locus, constant whenever conjugation
by a rational group element identifies two stabilizers. Its values off
the regular locus are immaterial. `TorusMass.Compatible` requires

* $r_G(x)=r_S(z)$ for every `InnerAt` identification of the chart tori,
  even without a condition taking $x$ to $z$,
* $r_H(y)=r_S(z)$ for each `ImageAt` identification carrying $y$ to $z$.

The constant prescription $1$ on all three groups is an example.

The conclusion supplies three `Kernel` objects with the given ambient
measures, satisfying `OrdinaryContext.Compatible`. Each satisfies
`IsKernel`, and each chart identification above induces an isometry
of Cartan spaces with compatible measures under exponentiation.
`TorusMass.RealizedBy` prescribes the stabilizer Haar measure by
$$
  \int_{J_x} dt_x = r(x)
$$
on each group, using [the largest compact subgroup convention](../LieTrace/OrdinaryTorusMeasure.md).
The quotient measure uses this $dt_x$ and the given ambient measure.
No identification of this $dt_x$ with the exponential transport of
the self-dual Cartan measure is required. The Fourier kernel retains
the self-dual measures in its own defining formula.
