# Integral formulas in a Jacobian-normalized open chart

`HasTestIntegralOn μ D s v` means that for real smooth compactly supported tests
on the distribution domain with topological support in $s$, the complex value of
$D$ equals the integral of the test times $v$ against $μ$. This records only
an equality of Lean integrals. Local integrability is a separate condition.

For an open smooth chart $e$ with smooth inverse and a continuous linear
identification $L$ from the model space to the ambient space, take additive Haar
measure $μ$ on the finite-dimensional model and its image under $L$ on the ambient
space. `integral_jacobianNormalizedOpenChartTestCLM` applies the change of variables
formula to $L^{-1}e$. The transported test vanishes outside the image and its
inverse absolute Jacobian cancels the Jacobian of the substitution.
`HasTestIntegralOn.normalizedChart` therefore transfers the integral identity
to the chart wherever the chart maps into $s$ and the new density agrees with
$v\circ e$. The support inclusion for the transported test restricts the use
of the original identity to the allowed region.

`HasTestIntegralOn.of_productFiberIntegralTest` treats a distribution on a
product that factors through integration over the second variable. Assume the
density pulled back from the first variable is known on the preimage of $s$,
with the base density locally integrable throughout the base domain. Lift a
base test by multiplying by a smooth test of mass one in the nonempty second
domain, using `exists_normalized_smoothTest`. The lift has topological support
in the preimage of the original support. Integration in the second variable
recovers the original test, and `integral_productFiberIntegralTest_mul` gives
the desired base integral by Fubini. These two transfer rules are derived from
the chart and product test constructions for use in distributional descent.
