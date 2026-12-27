# Specialization from a single Jacquet comparison

This is a criterion for the two functional identities of AGIKMS v3, Theorem 1.8.1, in the nonarchimedean compact model. It combines the reduction of §§2.1–2.3, the scalar comparison of §2.6, and the regular specialization in `RegularFrame`. The test uses the **unnormalized** Weyl entry at the comparison parameters. The conclusion uses the normalized operator at zero.

For a given Jacquet line, `Probe` fixes a flat family of sections whose source value is nonzero at zero. It requires source multiplicity one at zero and the proposed scalar identity on that family on a set accumulating at a point of the Jacquet domain. `Probe.toSingle` pulls the target functional back by the compact representative and checks the two character equations. `Probe.uniform` uses the analytic tests from the Jacquet continuations and `SingleFlatTest` to deduce the identity on all sections simultaneously in a punctured neighborhood of zero.

For `ordinary_of_probe` the scalar is the product of the coefficients of the prescribed inversion list. Meromorphicity follows from the spectral product, and the height model gives regularity of the action on the fixed source space. The reflected-line specialization yields
\[
  \Omega_w(0)\circ R(w,0)=\Omega(0).
\]
The lift has its own source and target parabolics. This form allows the ordinary classical target and the twisted general linear target when the corresponding data are supplied.

For `exceptional_of_probe` the Weyl map at zero is on the original parabolic. The one test is taken on the source for the residual representative \(w\varepsilon^{-1}\). `probeBack` pulls this section back by \(L(\varepsilon)^{-1}\). Membership of \(\varepsilon\) in the compact subgroup preserves flatness, and the induced equivalence of the spaces of Whittaker functionals transports their dimension. Translating the residual operator recovers the original unnormalized Weyl entry. With the canonical alignment on the target, the resulting equality is
\[
  \Omega_w(0)\circ R(w,0)=\Omega_\varepsilon(0)\circ L(\varepsilon).
\]
No second meromorphic continuation on the residual source is needed. These criteria leave the reflected-line data, Jacquet continuations, signed transport, inversion list, and the scalar computation on one flat family as hypotheses.
