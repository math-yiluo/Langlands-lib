# The isometry of the synthesis from the inverse identity

This module proves
`Langlands.HarishChandraSchwartz.RationalSourceSynthesisIsometryReductionStatement`
(module `RationalSourceSynthesisIsometry`): at one special-vertex compact `K`,
the Levi quotient Haar measures normalized by `K`, every closed matrix height
and all comparison and density data with compact `K`, the inverse identity of
Théorème VII.2.5 of J.-L. Waldspurger, *La formule de Plancherel pour les
groupes p-adiques (d'après Harish-Chandra)* (2003), implies its first
assertion, the isometry \((\kappa(\psi'),\kappa(\psi))_G=(\psi',\psi)\). The
theorem is `Langlands.HarishChandraSchwartz.rationalSourceSynthesisIsometryReduction`.

The names `GlobalSynthesis.`, `GlobalForm.`, `WavePacketPairing.`,
`SynthesisInverse.`, `SourcePacket.`, `SourceForm.` and `SourceMeasure.` below
are in `Langlands.HarishChandraSchwartz.RationalSemistandard`, as are
`exists_norm_sourceCoefficient_le_rationalXi`, `ModularNormalization`,
`temperedInductionAt` and `rationalSemistandardDensitySign`. The other names, including those with the
prefix `Space.`, are in `Langlands.HarishChandraSchwartz`.

## Route of the Lean proof

The proof follows formula (1) in the proof of Proposition VII.2.2 (printed
p. 319): for a smooth section \(\psi'\) of a component \((\mathcal O,P)\) and a
Schwartz function \(f\),
\((f_{\psi'},f)_G=\int_{\mathcal O}\mu(\omega)(\psi'_\omega,\hat f(\omega,P))\,d\omega\).
The Library proves this formula as
`WavePacketPairing.packet_pairing_eq_componentForm`, given the nonnegativity
of the density, the double integrability
`WavePacketPairing.OrbitProductIntegrabilityStatement` at the component, and
the smoothness of the Fourier component of `f`.

1. `orbitProductIntegrability_of_compact`. When the compact pictures use `K`
   and `ρ` is a closed immersion, the double integrability holds at every
   full index and for every presentation: for every smooth section `v` and
   every Schwartz function `f`, the function
   \((g,\omega)\mapsto\overline{\mu(\omega)E(v)(\omega,g)}\,f(g)\) is integrable
   for the product of the Haar measure of `G(F)` giving `K` mass one and the
   orbit measure `SourceMeasure.normalizedOrbitMeasure`. This is the absolute
   convergence that the source draws from Lemma VI.2.2 (printed p. 298). The
   proof:
   - `hasSpecialPacketCompact` and `rationalXiSquareIntegrable_of_upperBound`
     give the `L²` weight condition at `K` for the closed height, and
     `rationalL2Weights` the corresponding `L²` weights;
   - `Ξ` has tempered growth, so `Space.integrable_mul` makes \(f\,\Xi\)
     integrable on `G(F)`;
   - `exists_norm_sourceCoefficient_le_rationalXi` bounds the coefficients of
     `v` on the whole orbit by one constant times `Ξ` (Lemma VI.2.2);
   - the orbit is compact (`SourcePacket.sourceOrbit_compactSpace`), the
     density is continuous (`SourceForm.continuous_orbitDensity`), and the
     coefficients are continuous in each variable
     (`SourcePacket.continuous_coefficient`);
   - `integrable_prod_mul_of_le_weight` combines these into integrability on
     the product, and the integrand is rearranged pointwise.

   No property of the component beyond these is used: in particular neither
   cuspidality of `f` nor properness of the parabolic.
2. `pairing_weightedSynthesis_eq_finsum`. For a smooth finite-support family
   `f'`, a Schwartz function `f` whose Fourier components are smooth sections
   `w θ`, nonnegative density and the double integrability at every index,
   the integral pairing of the weighted synthesis
   `GlobalSynthesis.weightedSynthesis` of `f'` with `f` is the finite sum over
   the indices of `GlobalSynthesis.sourceWeight` times
   `GlobalForm.componentForm` of the component of `f'` and `w θ`. The proof
   writes the synthesis as a finite sum (`GlobalSynthesis.weightedSynthesis_eq_sum`),
   exchanges the integral with the finite sum (each term is integrable by
   step 1, integrated over the orbit), and applies
   `WavePacketPairing.packet_pairing_eq_componentForm` at each index. The
   Fourier components of `f` are those of
   `rationalSemistandardFourierFamily`, which is defined from the `L²` weight
   condition `SquareIntegrableWeight`, the modular normalization
   `ModularNormalization p` at every index and the tempered coefficients of
   the induced square-integrable representations; the theorem takes these
   three as hypotheses.
3. `rationalSourceSynthesisIsometryReduction`. Given the data and the
   premises of the isometry target, the hypothesis yields
   `SynthesisInverse.SynthesisInverseStatement` at the same data. Its three
   premises that the isometry target does not take are supplied by the
   Library: the modular normalization by
   `rationalSemistandardModularNormalization hG hi`, the tempered coefficients
   by `temperedInductionAt` from the special compact properties and the
   closed height, and the dense positivity of the density by the second half
   of `rationalSemistandardDensitySign`. `SynthesisInverse.fourier_synthesis`
   then says that the Fourier family of \(\kappa(\psi)\) is \(\psi\). The
   form is unfolded by `GlobalForm.invariantGlobalForm_apply` and
   `GlobalForm.rawGlobalForm_finsum` into the finite sum of step 2, which
   applies with `f = κ(ψ)`, `w θ` the components of `ψ`, and the
   integrability of step 1.

## Source

J.-L. Waldspurger, *La formule de Plancherel pour les groupes p-adiques
(d'après Harish-Chandra)*, J. Inst. Math. Jussieu 2 (2003), 235–333,
[DOI](https://doi.org/10.1017/S1474748003000082), registered as
`waldspurger-2003-plancherel`. Printed page = PDF page + 234.

- Lemma VI.2.2, printed p. 298.
- Lemma VII.1.1 (ii), printed p. 314.
- Proposition VII.2.2 and formula (1) of its proof, printed pp. 318–319.
- The form on \(C^\infty(\Theta)_{\mathrm{inv}}\), end of VII.2, printed
  p. 319.
- Théorème VII.2.5, printed p. 320.
