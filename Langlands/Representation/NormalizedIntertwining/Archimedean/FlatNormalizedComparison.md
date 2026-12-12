# Archimedean intertwining integrals and normalized flat families

Mœglin and Waldspurger define the determinant twists, the unnormalized intertwining integral \(M\), the inversion product \(r\), and the normalization \(N=r^{-1}M\) in *Le spectre résiduel de GL(n)*, §I.1, printed pp. 606–607. Their integral uses the field measure self-dual for the chosen additive character. [Mœglin–Waldspurger](https://www.numdam.org/item/ASENS_1989_4_22_4_605_0/)

For the field with its Borel measurable structure, `FlatNormalizedComparisonStatement` uses the block parameters, the unnormalized presentation for the self-dual measure, and the cleared identity from `IsNormalizedPresentation`. The theorem `flatNormalizedComparison` holds for an archimedean `ParameterSystem` with the Borel measurable structure, in particular `realParameterSystem` and `complexParameterSystem`.

The unnormalized presentation supplies a chamber where \(P_0.\mathrm{den}(s)\) is nonzero and \(P_0.\mathrm{value}(s)\) equals the integral for the self-dual measure. If the field measure is multiplied by \(\kappa>0\), its product over the inversion coordinates is multiplied by \(\kappa^d\), where \(d\) is the cardinality of those coordinates. The proof applies this measure identity to each section and group element. It cancels \(P_0.\mathrm{den}(s)\) in the cleared normalization identity to obtain

\[
  \bigl(r_{\rm den}(s)P.\mathrm{den}(s)\bigr)\cdot A
    = \bigl(\kappa^d r_{\rm num}(s)\bigr)\cdot P.\mathrm{num}(s)
\]

for every integral map \(A\) in the chamber for the rescaled measure. The formula holds at the zeros of the scalar factors on either side as well.

A compact restriction realized at one exponent lifts at every exponent by `changeExponents`. Restriction is injective, so these lifts are unique. The proof uses `MeromorphicFamily.differentiable_num_eval_changeExponents` for the permuted target exponents and composes with the affine complex line \(z\mapsto s_0+zu\). This gives an entire numerator evaluation at every group element.
