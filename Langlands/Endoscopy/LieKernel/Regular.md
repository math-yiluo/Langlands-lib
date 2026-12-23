# The regular set and the factors in exponential coordinates

`RegularStatement` combines two assertions for a connected reductive group over a characteristic-zero nonarchimedean local field. Both concern the actual [rational stabilizers and Cartans](Analysis.md).

## Regular locus

`RegularLocusStatement` asserts that the regular semisimple set is open and of full additive Haar measure. For a regular $x$ almost every vector in $\mathfrak t_x$ is regular with stabilizer $T_x(F)$, for any additive Haar measure there. On an ambient neighborhood of $x$ every $y$ is regular, the absolute half-discriminant is unchanged and $T_y(F)$ is rationally conjugate to $T_x(F)$.

The two null sets have different ambient measures. On a Cartan the excluded directions come from root hyperplanes. On the entire algebra the appropriate polynomial is a **fixed** coefficient of the characteristic polynomial of the adjoint operator. The determinant on the quotient by the pointwise kernel of that operator need not vanish on singular semisimple elements. The local conjugacy assertion comes from the submersion by conjugation of nearby Cartan elements.

## Normalizations

`NormalizationStatement` applies to any coherent orbital measures, invariant pairing and unitary additive character, independently of the coefficient function. It asserts that exponential factors $a,b$ exist. The ambient factor $a$ is unique and the factors $b(x)$ are unique at regular arguments. For a fixed normalization $b(x)$ depends only on the rational conjugacy class of the centralizer and is constant on a neighborhood of each regular point. There is no restriction on the values of $b$ at other points.

This uses the two local measure comparisons [on the group](AmbientExponential.md) and [on a regular torus](CartanExponential.md). Transport of the restricted pairing and coherence of the torus measures explain the dependence on the conjugacy class.

## Origin

These assertions isolate geometric and measure facts underlying J.-L. Waldspurger, *Une formule des traces locale pour les algèbres de Lie p-adiques* (1995), I.5–I.7 pp. 45–46, especially the Weyl formula I.6(2), and the use of independent torus measures in *Le lemme fondamental implique le transfert* (1997), §1.1 pp. 153–154.
