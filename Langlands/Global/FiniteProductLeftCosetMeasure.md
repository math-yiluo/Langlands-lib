# Measures on finite products of discrete left quotients

For a finite family of topological groups \(H_i\) and subgroups
\(\Gamma_i\), the coordinate maps give a homeomorphism
\[
(\textstyle\prod_i\Gamma_i)\backslash(\textstyle\prod_i H_i)
  \;\cong\; \textstyle\prod_i(\Gamma_i\backslash H_i).
\]
This is `QuotientIntegration.leftQuotientPiHomeomorph`. The quotient relations are
coordinatewise, and the product of the open quotient maps is an open
quotient map. The product subgroup is discrete if each \(\Gamma_i\) is
discrete.

`LeftCosetSpace.FiniteProductLeftCosetMeasureStatement` concerns Polish
groups with their Borel structures, discrete subgroups, and locally finite
left-invariant Borel measures \(\mu_i\). It states that the induced
measurable equivalence carries the discrete quotient measure of
\(\prod_i\mu_i\) to the product of the discrete quotient measures of the
\(\mu_i\).

`LeftCosetSpace.finiteProductLeftCosetMeasure` proves the comparison using
the fundamental-domain construction of discrete quotient measures. The
product of the Borel fundamental domains meets every left coset in exactly
one point, by coordinatewise existence and uniqueness. Restricting the
product measure to this product of domains gives the product of the
restricted measures. The pushforward through the coordinate quotient maps
then gives the claimed equality. Local finiteness on the second-countable
groups and quotients supplies sigma-finiteness for the two product measure
formulas.
