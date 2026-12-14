# Normalized power matching near a semisimple unit

Let $F$ be a nonarchimedean local field of characteristic zero and $M$ a nonzero finite-dimensional vector space over $F$. Assume `KPMezoAssumptionOne n r c`, $\dim_F M\le r$, a primitive $n$th root of unity in $F$, and $n\ne 0$ in $F$. Put $A=\operatorname{End}_F(M)$ and fix a Haar measure on $A^\times$.

For any semisimple unit $s$ and Schwartz–Bruhat test $g$ on $A$, `kpPowerOrbitalGerm` gives a test $f$ on $A$ satisfying `KPPowerOrbitalGerm`. This means that there is a neighborhood of $s$ in $A$ with the following property. Whenever $z$ in this neighborhood has regular $z^n$, the element $z$ is regular and the orbital integrals satisfy

$$
  \Delta(z) O_z(f) = \Delta(z^n) O_{z^n}(g).
$$

Here $\Delta$ is `kpLieDelta`, the square root of the absolute value of the Lie discriminant. `KPOrbitalMatchVia` uses the identity on the common stabilizer and compatible quotient measures. The neighborhood is allowed to depend on $g$. No regularity is required at $s^n$.

## Derivation

This is a consequence of `kpPowerSliceGerm` and the openness in `KPSemisimpleSlice`. The argument extending the comparison off the slice works for finite-dimensional semisimple algebras.

1. `kpOrbitalMatchInner` transports a stabilizer Haar measure and its quotient measure by the inner automorphism. The ambient Haar measure is unchanged by `unitGroupUnimodularity`. The quotient change of variables gives an integral against the conjugated test, which has the same value by `orbitalDistribution_isConjugationInvariant`. The Lie discriminant is unchanged by `adjointEta_algEquiv`.
2. `KPOrbitalMatchVia.conjugate` composes with the inner match on one side and cancels the identical conjugation of the stabilizer on the other. Conjugation preserves regularity by the characteristic polynomial and rank formulas under algebra equivalences.
3. `kpEventuallyOfSlice` uses the inverse of the chart $X\mapsto s(1+X)$ inside the centralizer of $s$. Conjugating points of the slice near $s$ gives a neighborhood in $A$ by openness at $(1,s)$. Since inner automorphisms commute with taking powers, `KPPowerSliceGerm.ambient` applies this observation to the comparison. Semisimplicity of left multiplication follows from the squarefree minimal polynomial of $s$.

This comparison concerns the algebra and its unit group. It does not involve the covering cocycle.
