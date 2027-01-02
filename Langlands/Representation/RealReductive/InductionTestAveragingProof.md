# Smooth induction from complex tests

The proof of `InductionTestAveraging` extends `averagedSection` from real to complex tests and establishes continuity in the smooth topology. For a fixed $g$, the inverse image of a compact subset of the ambient units under $s\mapsto gs$ is compact in the inducing subgroup. This follows from compactness of the inverse image in the group, translation by $g$, and closedness of the inducing subgroup. The integrand is continuous and has compact support there, hence is integrable.

Splitting a test into its real and imaginary parts expresses its average as the corresponding complex linear combination of two smooth sections, by `averagedSection_mem`. Linearity follows pointwise from the integral.

For continuity, first fix a compact support $K$ inside the domain. At any $g$, all the integrands are supported on the same compact inverse image of $K$. Joint continuity of test evaluation and continuity of the inducing action on the fixed vector give continuity of the integral as a function of the test by the bilinear parametric integral lemma. In particular one gets a continuous map to the product of copies of the inducing space indexed by the maximal compact subgroup.

The smooth section space maps continuously and injectively to that product by compact restriction. The space of smooth tests supported in $K$ is complete and Baire by `CompactTestCompleteness`, and first countable by its derivative coordinates. The closed graph lift `frechetClosedGraphLift` therefore gives continuity into smooth induction on this space of tests. The universal property `TestFunction.continuous_iff_continuous_comp` yields continuity on all tests.
