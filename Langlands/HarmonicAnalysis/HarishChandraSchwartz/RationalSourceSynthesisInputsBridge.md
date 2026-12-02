# The wave-packet hypotheses of the degree-zero operator from the source inputs

`rationalSourceSynthesisHypotheses` specializes the four closed statements of
`RationalSourceSynthesisInputsStatement` to one group, a special-vertex
compact `K`, quotient measures equal to `sourceQuotientHaar`, compact data
and density data with compact `K`, and a Weyl section comparison `C`. The
degree-zero construction uses the four resulting hypotheses.

- `SynthesisInverse.SynthesisInverseStatement` for `C` and `Q` (Theorem
  VII.2.5);
- `GlobalSynthesis.ProperOrbitSymmetryStatement` for the presentations of
  `C` (Remark VIII.2.2);
- `GlobalSynthesis.ComponentContinuityStatement` (Proposition VI.3.1);
- `GlobalSynthesis.ProperPacketConvolutionVanishingStatement` asserts that
  convolution in either order of a cuspidal Schwartz function and a proper
  wave packet vanishes for the source Haar measure, as in the proof of
  Lemma VIII.2.3.

The first three are direct applications of the conjuncts. The fourth is
`GlobalSynthesis.properPacketConvolutionFromFourier` applied to the
integrability conjunct derived from Lemma VI.2.2. At each index,
`fourierAnalyticAt` gives the analytic inputs, with the Haar measure on the
radical `U` giving `K ∩ U` mass one.
`rationalSemistandardFourierFamilySmoothness` gives smoothness of the Fourier
components. `rationalCuspidalSemistandardComparison` gives their vanishing at
proper indices for cuspidal functions, and
`isInvInvariant_of_squareIntegrableWeight` gives inversion invariance of the
source Haar measure.

[Waldspurger (2003), VI.2.2, VI.3.1, VII.2.5, VIII.2.2 and VIII.2.3, printed pp. 298, 302–305, 320 and 322](https://doi.org/10.1017/S1474748003000082)
