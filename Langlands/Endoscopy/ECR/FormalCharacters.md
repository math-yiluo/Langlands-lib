# Detecting formal packet identities by characters

[Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, Appendix C.4](https://arxiv.org/abs/2410.13504v3) compares weighted sums of the characters of derivatives with weighted sums of target characters. `Spectrum.branching_iff` isolates the linear algebra for passing from such an equality on all tests to a formal identity. The same argument applies to the weighted induction identity used for the reduction of §5.2.

Let $D$ send each source label to a finite formal complex combination of target classes. `realize` extends the target characters linearly to these combinations. `weightedValue` sums their evaluations over all occurrences, with weights given by the source pairing at $b$. There is no component index divisor or shift by an Arthur element in this sum. On the target side use the pairing at $q(b)$ and take each label once per occurrence.

If the irreducible target characters are linearly independent as functions of full tests, the two sums agree at every $b$ on every test exactly when `PairedPacket.Branching` holds. Unfolding the latter gives the `WeightedIdentity` used for derivatives as well. The proof applies `realize` to both formal sums, uses its value on singletons and recovers equality by injectivity. Additivity of characters for a particular splitting of tests propagates to the weighted sums by finite distributivity.

This calculation assumes character independence. It does not construct the operation $D$ or establish the distributional equality, including removal of the scalars in Proposition C.4.1.
