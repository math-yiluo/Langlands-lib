# Rankin–Selberg roots on the cut lines

Let \(\Delta_i,\Delta_j\) be the segments of two irreducible
square-integrable blocks, with lengths \(m_i,m_j\) and equal cuspidal rank.
Write \(L\) for the certified reciprocal Rankin–Selberg polynomial of the
first block paired with the smooth dual of the second. Suppose
\(\operatorname{Re}z=k-(m_i+m_j-2)/2\) for \(0\le k<\min(m_i,m_j)\).
`discretePairCutLPolynomial` proves that \(L(q^{-z})=0\) when the
\(|\det|^{i\operatorname{Im}z}\)-twist of the first centered base is
isomorphic to the second centered base.

The proof transports the block-pair certificate to the actual tempered
actions and uses the centered-segment product, which follows from
Jacquet–Piatetski-Shapiro–Shalika (1983), Theorem (8.2). At index \(k\)
the real shift cancels \(\operatorname{Re}z\). For the centered cuspidal
pair, `supercuspidalEqualRankLFactor` uses the contragredient formulation
of Proposition (8.1)(ii), as stated by Henniart (2002), §3.3, p. 598.
The JPSS printing on p. 443 omits the dual on the second argument of
the twist criterion. Applied to the first base paired with the smooth
dual of the second base, the corrected criterion compares a twist of
the first base with the smooth bidual of the second base. Smooth biduality
gives the required identification from the hypothesis.
The coefficient \(q^{i\operatorname{Im}z}\) supplied by this twist makes
the corresponding Euler factor vanish at \(q^{-i\operatorname{Im}z}\).
Thus the indicated factor in the centered-segment product is zero.
