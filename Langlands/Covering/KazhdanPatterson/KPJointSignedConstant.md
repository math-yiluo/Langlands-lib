# The constant coefficient of the signed geometric period

For a signed pair $Q$ at a word $l$, write $s_l$ for `jointMomentScale`,
$B_Q$ for `splitSlope` and $Z_l(r)$ for the signed period difference with
the translated split quotient cutoff. `geometricConstant` is defined by
`limUnder` at positive infinity applied to $Z_l(r)-r s_l B_Q$.

Under the measure compatibility and normalization hypotheses, maximal
compactness, signed mass cancellation, radial models, unitary triangles
and split scalar and center matching, `exists_geometricConstant` proves
that the limit exists and evaluates it. There are constants $c,e$ common
to all words and pairs such that

$$
  \lim_{r\to\infty} (Z_l(r)-r s_l B_Q)
     =s_l\bigl(S_Q+c M_Q-n e E_Q\bigr),
$$

where $S_Q$ is `semisimpleConstant`, $M_Q$ is `jordanMass` and $E_Q$
is `jordanMellinConstant` for the covering test. In particular the
exceptional term carries the negative sign of the covering period.
The uniform estimate `coverJordan_translation` gives the hypothesis of
`tendsto_jordanMellinRemainder`. Subtracting this scaled limit from
`exists_period_mellin` gives the displayed formula.

For any choice of one signed pair at every word, `spectralAsymptotic_iff`
reduces `SpectralAsymptotic` with zero target to `SpectralCorrection`
for the function of these constants. Indeed, subtracting the two affine
asymptotics leaves a multiple of $r$ with a finite limit. This limit
must be zero, identifying the proposed correction with the constant at
each word. Conversely the scaled split slopes and the limits just proved
provide the asymptotic whenever the constants admit a common spectral
correction. This equivalence leaves the spectral representation of the
constants as a separate condition.
