# A single scalar test for determinant transport

This is a local consequence of the [one-row criterion](SingleRow.md) and the [finite family of signed sums](CharacterProbe.md). Its application to the identity parabolic uses the normalization in [AGIKMS, Remark 1.6.2 and §1.10](https://arxiv.org/abs/2410.13504v3).

Fix a packet, a character level and a sign $s$ representing the nonzero determinant value if there is one. `exists_cover` supplies such a sign. Take a `Probe` on component $D(s)+1$. Its existence follows from `probe_exists`. `ZeroAt` is the single scalar equation

$$\Theta_{L,s+s_\psi}(f)=0$$

for its test $f$. In particular, when $D(s)=1$ the test lies on the identity component. When $D$ vanishes identically we may use $s=0$ and a test on the other component.

Assume a regular Haar measure, a determinant twist $d$ on the spectrum and a pairing constant on each label. `Probe.action_iff` equates existence of an action lifting $d$ with the conjunction of `ConnectedAgreement` and `ZeroAt`. Indeed, `residualSpectrum` gives character independence and splitting of tests. The probe detects the entire complementary row, so `action_iff_row` applies. With determinant zero on the central relation, `Probe.orthogonal_iff` identifies the same conjunction with all the finite column equations of `CharacterLevel.Orthogonal` by the generator criterion.

If [orbit fibres](OrbitInvolution.md) are given, the character on the determinant kernel agrees with that of the mate. Constancy across copies gives `ConnectedAgreement` for any occurrence carrying the twisted label. Thus `separates_iff_probe` equates separation of all mates by one odd sign, when such signs exist, with `ZeroAt`.

In `WholeModel.generators_iff_trace` the identity presentation supplies constancy on labels. The value formula reads the shifted distribution on $f$ as the normalized trace sum at the residual letter $s$. The two Arthur shifts cancel, and the inverse index is nonzero. Hence the generator tests in the whole model are equivalent to connected agreement and vanishing of this one unnormalized trace sum, under the stated regularity and central determinant hypotheses. The model, connected agreement and the scalar vanishing still require verification in applications.
