# The two-block Weyl sum after shifting the Gram contour

`blockSwapIdentityPairing` is the compact average of the norm-one Levi pairing between the original section and the target test, evaluated at the target parabolic. For equal block sizes the source and target indices agree. Under automorphy and cuspidality of both functions, `integrable_blockSwapIdentityPairing` applies `memLp_blockSwapTest_of_cuspidal` to both at the target. Their product with the second factor conjugated is integrable on the compact group times the norm-one Levi quotient by Hölder's inequality. Integrating out the Levi variable gives the compact integrability.

`blockSwapGramWeylSum_shift` uses a finite enumeration of the matching Weyl classes with representative, conjugation and retraction data as in `exists_integral_compactHeightWavePacketGram_coordinates`. It assumes the Gram shift of the compact swap pairing with continuation $M$ and interchange of the swap integrations at the initial line to the right of that shift threshold. The profiles are smooth and compactly supported. If $i$ is the index of the swap, $W_w$ the contour weight in the transported direction for $w$, $A_i=M$ and $A_w$ the constant identity pairing otherwise, the resulting sum of integrals is
$$
c_J\left(\sum_w\int_{\mathbb R}\overline{(W_w A_w)(2\pi i x)}\,dx
 + \overline{W_i(1)R}\right),
$$
where $R$ is `rightHalfPlanePoleNumerator M 1`.

The proof applies `blockSwapGramWeylIntegrand_shift` to each class. At the swap it uses the given interchange and shift. Every other class is the identity with equal block sizes by `blockSwapMatchingWeylIndex_eq_or_one`. The constant scalar shift and constant-family interchange apply there by the compact integrability above. Their residue is zero. Integrability of each inner integral permits passage of the finite sum through compact integration. The residue sum then reduces to its single swap term.
