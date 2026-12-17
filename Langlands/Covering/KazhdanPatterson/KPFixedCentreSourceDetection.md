# Detecting a nonzero source coefficient

`HasKPSourceDetection` asks for a nonzero `HasKPTraceValue` on the closure of
the cuspidal source. The restricted tuple has prescribed factors at infinity
and at the finite places outside $Y$. On $Y$ the factors are central averages
of Schwartz–Bruhat functions for the specified measures and character.
The detecting operator only needs to be trace class on this one closure.

`HasKPSourceDetection.of_uncut` starts with a central test whose full average
has this product and whose uncut action on the source has a nonzero trace in
the sense of `HasKPBlockTrace`. The source must have the central character of
the test. `kpSourceAction.central` restricts the action on the ambient space,
so `KPTraceCentralTest.integral_cut_smul` evaluates the cut action by multiplying
the original one by the integral of the cutoff. This factor is nonzero by
`KPTraceCentralTest.cutScalar_self_ne_zero`, which uses the positive volume
of the quotient by the rational centre.

`HasKPSourceDetection.exists_factor` assumes irreducible admissible ordinary
local components and the compatible completion identifications. As in
`kpSourceAction.exists_factor`, `HasKPFullProducts.exists_indexed_factor`
applies to the normalized finite insertions. Here the reference tuple is the
detecting tuple. Evaluating the indexed identity at its own nonzero trace
shows that the common coefficient is nonzero. Applying the identity to
`kpSourceAction.traceValue` then gives `HasKPSourceFactor` for all ordinary
cuts with the same prescribed data. This argument leaves the construction
of a detecting tuple as a hypothesis.
