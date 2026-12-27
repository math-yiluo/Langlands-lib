# Product bases from orbital measures and finite transfer matrices

The added places in J. Arthur, *A stable trace formula I. General
expansions*, §2, p. 31, contribute bounded ordinary classes. The
measure conventions in §1, (1.4), and the expansion of transferred
orbital integrals in §8, (8.1), motivate the following sufficient
conditions on the added factor. The finite rank argument is internal.

`MeasuredClass` records a representative, a measure on its centralizer
quotient, a nonzero complex normalization, absolute convergence on the
finite Hecke tests, and the integral formula there. The central torus
is a parameter so that this data can be given before choosing a
presentation as a kernel. `UnipotentSeries.RawSource.independent`
opens the kernel presentation in the source and applies
`GlobalCentralExtension.independent_of_quotientMeasure`. The source
supplies the archimedean places and triviality on bounded central
elements outside the original set. The stabilizer condition, inclusion
of the finite Hecke tests and the conjugacy measure statement are
additional hypotheses.

A `TransferBlock` at an ordinary class consists of a finite set of
ordinary indices containing it and a finite set of extended indices.
Their transfer rows have support inside the ordinary set, are linearly
independent and number at least as many as the ordinary indices. The
sets may depend on the class. No global finiteness is required.

`TransferBlock.mem_span` applies the linear combination map for ordinary
orbital integrals to the rows. The transfer law gives the corresponding
extended functionals. Injectivity preserves independence. These
functionals lie in the span of the selected ordinary integrals and
their span has dimension at least the dimension of that space. Equality
of the two spans gives the desired membership.

`RawFamilies.productBasis` derives independence and spanning on the
enlargement from these data and uses the enlargement's stabilizer
condition. It still requires membership in the recursion, projection
of elliptic indices, compatibility of ordinary products, and regular
product data in the quasi-split case. Existence of the measured
realizations and the finite transfer blocks is conditional.
