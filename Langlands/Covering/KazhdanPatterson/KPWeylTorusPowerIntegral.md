# Integration of power fibres on maximal tori

`KPWeylTorusPowerIntegralStatement` is a change of variables for a [rational maximal torus](../../BaseChange/WeylIntegrationData.md) $T$ in $\mathrm{GL}_r(F)$ over a characteristic-zero nonarchimedean local field. For positive $n$ and any Haar measure on $T$, let $f,g$ be complex integrable functions on $T$. Assume $g$ vanishes outside the regular semisimple set and on that set equals the sum of $f(x)$ over $x^n=y$. The statement asks for

$$
\int_T g(y)\,dy=|n|_F^r\int_T f(x)\,dx.
$$

The sum uses ambient matrices and extends $f$ by zero outside $T$. Every root of a regular $y$ commutes with $y$ and thus belongs to $T$. This indexing allows direct comparison with the sum in the [character relation](KPCharacterLift.md).

The factor comes from the differential of the power homomorphism in translated coordinates, multiplication by $n$ on the $r$-dimensional torus Lie algebra. The fibre sum accounts for the multiplicity of the map. Omitting singular values requires controlling the exceptional locus where $x^n$ is singular. This internal formulation isolates these measure-theoretic issues from the orbital integrals in the [ordinary Weyl formula](../../BaseChange/WeylIntegrationFormula.md). It states the integral identity only.
