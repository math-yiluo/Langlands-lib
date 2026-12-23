# Proof of the reduction of the parabolic terms

This module proves the two statements of
`Langlands.Stabilization.Geometric.ParabolicReduction`. They are parts (a)
and (b) of Proposition 2.2 of James Arthur, *A stable trace formula III.
Proof of the main theorems* (`arthur-stable-trace-formula-III`), pp. 19–22.
The proof follows Arthur's. It uses Lemma 2.1 in the form proved in
`Langlands.Stabilization.Geometric.EllipticUnipotentReductionProof`
(`endoscopicEllipticReduction`, `stableEllipticReduction`).

## `endoscopicParabolicReduction`

The first conjunct is the summability hypothesis. For the identity:

1. Lemma 2.1(a), applied to the hypotheses it shares with the statement,
   gives
   \(I^{\mathcal E}_{\rm ell}(f,S)-I_{\rm ell}(f,S)=\sum_z(I^{\mathcal E}_{z,\rm unip}(f,S)-I_{z,\rm unip}(f,S))\).
2. Termwise, `CV.endoscopicTerm orbital f γ - CV.invariantTerm orbital f γ`
   is \((a^{G,\mathcal E}(\gamma)-a^G(\gamma))f_G(\gamma)\). By the
   coefficient hypothesis it equals the difference of the indicators of
   `CV.ΓEell` and `DV.Γell` applied to
   \(a^{G,\mathcal E}_{\rm ell}(\cdot,S)f_G\) and
   \(a^G_{\rm ell}(\cdot,S)f_G\) (`Set.indicator_mul_left`).
3. The orbital sums have finite support, so the difference of the two
   `finsum`s is the `finsum` of the differences (`finsum_sub_distrib`). The
   supports of the two indicator functions are the finite sets of
   hypotheses 9 and 10 (`Set.support_indicator`). So the sum splits again,
   and `finsum_mem_def` identifies the two parts with
   \(I^{\mathcal E}_{\rm ell}(f,S)\) and \(I_{\rm ell}(f,S)\). This is
   \(I^{\mathcal E}_{\rm orb}(f)-I_{\rm orb}(f)=I^{\mathcal E}_{\rm ell}(f,S)-I_{\rm ell}(f,S)\).
4. `HasSum.tsum_eq` turns the sum over \(t\) into
   \(I^{\mathcal E}(f)-I(f)\). Substituting the geometric expansions, steps 1
   and 3 give (2.4) by ring arithmetic.

## `stableParabolicReduction`

The first conjunct is the summability hypothesis. For the identity:

1. Lemma 2.1(b) gives
   \(S^G_{\rm ell}(f,S)=\sum_z S^G_{z,\rm unip}(f,S)\).
2. For every \(\delta\), `CV.residualTerm orbital f δ` equals the indicator
   of `CV.ΔEell` applied to \(b^G_{\rm ell}(\cdot,S)f^{\mathcal E}_G\) at
   \(\delta\). If \(\delta\) lies in `DV.Δ`, both sides vanish, since
   \(f^{\mathcal E}_G(\delta)=0\) for unstable \(f\) by the definition of
   `DV.Δ`. Otherwise the hypothesis from Proposition 10.3(b) of STF I
   applies.
3. Summing, \(S^G_{\rm orb}(f)=S^G_{\rm ell}(f,S)\) (`finsum_congr`,
   `finsum_mem_def`). This step needs no finiteness, because the two sums
   agree term by term.
4. `HasSum.tsum_eq` turns the sum over \(t\) into \(S^G(f)\). The geometric
   expansion and steps 1 and 3 give (2.5).

`parabolicReduction` is the conjunction of the two theorems.
