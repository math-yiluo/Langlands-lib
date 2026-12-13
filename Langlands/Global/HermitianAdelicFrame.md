# Adelic frame measures and their finite box tests

`adelicFrameMeasure` combines the real chart measure $\lambda_i$ of `HermitianFrameMeasure` and a finite-place measure $\nu_i$ for each rational symmetric level. With multiplicities $m_i$ the resulting measure on real and finite triples is
$$
\sum_i\max(m_i,0)(\lambda_i\otimes\nu_i).
$$
This is the product description underlying the real box sum of `HermitianFrameExpansion`. We assume the finite-place measures are s-finite for the product formula.

Restricting to the inverse image of the finite lattice box $U$ and projecting to the real coordinate gives `frameMeasureSum`. Indeed a measurable set $S$ of real triples corresponds to the rectangle $S\times U$ before projection. Applying the formula for product measures to each summand proves `map_restrict_adelicFrameMeasure`. The integral identity for `frameBoxTest` follows from the indicator and pushforward formulas.

Each real box sum gives full measure to the patch with invertible middle entry, by `ae_frameMeasure`. A measure of temperate growth is finite on compact sets because its integrable negative power of $1+\|x\|$ has a positive lower bound there. Thus for two box sums of temperate growth the restriction and compact finiteness hypotheses of `masses_eq_of_frameMeasures` hold. The integral identity transports a uniform discrepancy bound for transformed box tests to the required real bound. With the nonnegativity, finite fiber, support, box and second-kind hypotheses, `masses_eq_of_adelicFrameMeasure` concludes $m_a=m_0=c$ when the second set of multiplicities is constant at $c$.

This implication assumes the bound and the growth conditions. The finite-place measures and multiplicities are parameters.
