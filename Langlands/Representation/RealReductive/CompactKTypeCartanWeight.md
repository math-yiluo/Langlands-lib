# Cartan characters of differentiable compact types

This gives the passage from a differential weight to an actual torus
character in the setting of the finite compact Weyl numerator. Compare
N. R. Wallach, *Real Reductive Groups I* (1988), §1.7.5, p. 38, on torus
isotypic spaces and Lie algebra weight spaces. Here only the implication
from an occurring weight to a character is used. It needs neither
irreducibility nor a dimension bound.

`compactCartanToMaximalCompact` is the continuous inclusion. Indeed,
`compactCartanExponential` writes every point of the compact Cartan subgroup
as an exponential of an element of the compact Lie algebra.

For $x$ of weight $\nu$, `IsKTypeDifferential.exp_apply_of_mem_weight`
computes $\sigma(\exp X)x=e^{\nu(X)}x$. Translation of the derivative at
the identity gives $f'(t)=\nu(X)f(t)$ for every matrix coefficient
$f(t)=\ell(\sigma(\exp tX)x)$. Multiplication by $e^{-t\nu(X)}$ makes
this function constant, and linear forms separate vectors.

If $x\ne0$, choose $\ell(x)=1$. On the compact Cartan subgroup the
coefficient $b\mapsto\ell(\sigma(b)x)$ is continuous and gives the scalar
on the line through $x$, so it is multiplicative. Lifting it to the units
of $\mathbb C$ gives the continuous character required by
`IsKTypeDifferential.isAnalyticallyIntegral_of_weight`.

Source `wallach-1988-real-reductive-groups-i`, SHA-256
`c021af2481d3ab479ab1cca0ae66e3e077fcfdec11b77df02b4b91cd31ba8dc9`.
