# Cuspidal data attached to a Vogan character

`VoganCharacterData.HasCuspidalData` uses the parabolic pair's `zeroLeviSubgroup` for \(M\) and its `splitSubgroup` for \(A\). It identifies \(A\) with the split factor of the Cartan and \(MA\) with its centralizer. The split restriction of Γ fixes the differential exponent. The representation of \(M\) is irreducible and unitary, with square-integrable matrix coefficients for a Haar measure on \(M\). The realization of \(M\) uses the subgroup embedding and the zero-Levi Lie algebra of the pair.

`RealReductiveGroup.IsHarishChandraModel` identifies a pair module with the smooth, maximal-compact-finite vectors of a Fréchet representation. Its Lie action agrees with the differential on the real form, and its compact group action agrees with the restricted group action.

`IsCompactFactorStandardModule` uses a compact Cartan inside \(M\) whose Lie algebra and subgroup map to the compact factor of the original Cartan. The weight and character are the pullbacks of the original ones. `IsCompactCartanInduction` then selects the θ-stable Borel by positive root spaces for this weight, with the Cartan as Levi. Its input is a line on which the compact group acts by the pulled-back character divided by the noncompact nilradical determinant. The Lie algebra acts by the pulled-back weight minus the half-sum of roots of the Borel. `IsStandardInduction` applies the full nilradical determinant twist and the derived Zuckerman functor in the degree of the compact nilradical. The resulting pair module realizes \(X_M(\gamma|_T)\).

## Source

David A. Vogan, Jr., *Representations of Real Reductive Lie Groups*, Birkhäuser, 1981. Definition 6.6.11 and Lemma 6.6.12, printed pp. 418–419, specify the cuspidal data and the association. Definition 6.6.8 and Theorem 6.6.9, printed p. 417, give the discrete-series condition and its compact Cartan characterization. The construction inside \(M\) is the compact Cartan instance of Definitions 6.5.1–6.5.2 and Proposition 6.6.2, printed pp. 392–393 and 410–412.

The Library source is `vogan-1981-representations-real-reductive` at SHA-256 `32dd344b307e26f05e45707df8470a223e9791da4ce1c76f0c26f829c447f55f`.
