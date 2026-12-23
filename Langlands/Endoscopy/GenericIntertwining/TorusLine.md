# Exponential lines and scalar tests of continued operators

This is an auxiliary analytic construction for the nonarchimedean reduction in AGIKMS v3, §§2.1–2.3. It explains how to restrict the rational standard operators in `StandardRegular` to a complex parameter. The results use the rational valuation image of the Levi, so no choice of coordinates on the character torus enters their statements.

## Lines on the character torus

A `TorusLine` consists of an unramified character and a complex linear parameter on the additive valuation image. At $z$ multiply the starting character by the exponential character of $z$ times this parameter. If the valuation of $g$ has parameter $a$ and the residue cardinality is $q$, the multiplier at $g$ is $\exp(-za\log q)$. For a connected reductive group `join` uses a complex lift of the ratio of two characters to place the first at zero and the second at one.

`regular_analytic` proves that a regular scalar function becomes entire. The evaluation generators satisfy the displayed exponential formula, and induction on the generated algebra handles constants, sums and products. If the scalar is nonzero at one value, the identity theorem on the complex plane rules out zeros accumulating anywhere. Thus `eventually_ne_zero` applies even at a zero, on a punctured neighborhood.

## Varying linear functionals

Fix a rational operator presentation and a source vector. Suppose that each fixed target vector gives a meromorphic scalar on a set $U$ under a family of linear functionals. The polynomial numerator on the source vector has a finite expansion with regular coefficients and fixed output vectors. Applying the functionals term by term gives `numerator_meromorphic`. If the line meets the denominator's regular locus, `test_meromorphic` divides by the denominator and transfers the result by equality on punctured neighborhoods. Values assigned at zeros are arbitrary. There is no assertion of holomorphy at a zero.

## A maximal step

For `CompactModel.ContinuedStep`, one simultaneous regular value suffices for simultaneous regularity on a punctured neighborhood of every parameter. `exists_line` joins any prescribed character to a point of the common initial open set, where all three denominators are nonzero. The direction supplied this way depends on that point. Applying the result to a separately prescribed direction requires a simultaneous regular value on that line.
