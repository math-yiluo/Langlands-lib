# Compact operator traces on regular elliptic power classes

`KPSectionOperatorExpansion` expresses a pair of traces by class functions as in `KPSectionPowerExpansion`. For each rational $x$ with regular elliptic $x^n$, the linear term at $x$ and the cover term at $x^n$ are expressed on the same quotient. For any compatible geometric measures $d$ for the linear class, the linear value is `d.term F` and the cover value is the integral of `kpTraceProjectedOrbit` against `kpTraceWeightedMeasure d`.

## Hypotheses and proof

`kpSectionOperatorExpansion` assumes continuous compactly supported tests, the operator trace identities, anti-genuineness on the cover, and two-sided Haar measures related by projection. On rational conjugacy classes meeting the nonzero loci, it requires regular ellipticity of the power on the linear side and regular ellipticity with an $n$th power determinant on the cover side.

1. A root of a regular elliptic power is regular elliptic by `kpTrace_elliptic_of_power`. Apply `kpTraceOperatorTrace.expansion` to both sides, using compactness of the rational centralizer quotients and closedness of the regular orbits on the norm-one linear group and the split-centre quotient of the cover.
2. Use `kpTraceFiniteExpansion.class_sum` with `kpTrace_linear_measures` and `kpTrace_cover_measures`. A nonzero term forces a nonzero test value on the orbit. This gives the linear support condition directly.
3. On the cover, anti-genuineness makes a class with nonzero term good by `kpTrace_good_of_term_ne_zero`. The good class criterion `WeilHilbertSymbol.good_rational_iff_normalize_pow`, applied with `kpGoodRegularSupport`, gives a rational root of the normalized matrix. The determinant hypothesis and `kpSection_power_of_normalize` give a rational root of the matrix itself.
4. For a regular elliptic power use `kpTrace_good_power` and `kpTrace_good_term` to identify its cover term with the projected integral. The weighting already includes the rational centralizer volume.

This adapts the geometric expansion in `KPTraceOperatorComparison` to compact tests with a rational determinant restriction. It imposes no equality between the two traces.
