# Imaginary-axis inputs from the local packet inner product

`eisensteinTruncationImaginaryInputs` uses the local inner product formula for smooth Eisenstein packets to obtain the continued weak Bruhat formula, imaginary continuation and Siegel decay of packets. The proof uses the existing reductions for the analytic steps.

The local inner product formula and unitarity of the intertwining operators give the local packet norm bound. Extending the bound to bounded coefficients yields holomorphy on the imaginary axis via Lapid's argument. The meromorphic continuation and absolute convergence give the simultaneous imaginary continuations. The analogous relative continuation provides the full-source terms for Delorme's weak Bruhat formula, where the proper-source exponents and the continued constant term supply the other hypotheses. The simultaneous continuations also give the weak constant-term cone approximation. Joint continuity, uniform temperedness and the two chamber height comparisons turn this approximation into Siegel decay for the packets.

`eisensteinTruncationImaginaryInputs_of_uniformAsymptotics` assumes `LocalTruncatedEisensteinFamilyUniformAsymptoticsStatement`. At one suitable maximal Iwasawa compact, this premise has two parts on the norm-one rational quotient.

- The pairing asymptotics, uniformly on compact sets of pairs of real coordinates whose imaginary parameters have equal central components and lie in the holomorphy domains. For truncation parameters far enough in a positive cone, both truncated families are square integrable. At every such pair where all coroot denominators of the finite main term are nonzero, their inner product differs from the main term by at most a constant times an exponentially decreasing function of the truncation parameter. The error estimate is asserted only on this nonzero-denominator locus.
- For a single holomorphic family and a compact set of real coordinates whose imaginary parameters lie in its domain of holomorphy: beyond a truncation threshold, the truncated family is jointly almost everywhere strongly measurable in the spectral and quotient variables, and for each such truncation parameter its fibrewise \(L^2\) norm is bounded uniformly on the compact set.

The standard packet limit uses the joint measurability and the locally uniform \(L^2\) bound for both families.

`localTruncatedEisensteinFamilyUniformInnerProduct_of_asymptotics` adds the orthogonal projection property of truncation. The proof applies the standard packet limit with the integrated main-term limit, pointwise continuation, joint root hyperplanes, intertwining expansions and standardization.

The pairing asymptotics are the uniform version of Lapid 2011, Proposition 1, equation (2). The local packet formula, bounded-coefficient norm estimate and holomorphy argument are his Proposition 2, Lemma 10 and Proposition 6. The weak formula and packet decay are Delorme 2023, (4.3) and Proposition 5.4. [Delorme, *On the spectral theorem of Langlands*](https://doi.org/10.1016/j.aim.2023.109107)
