# A maximal zero face of a normalized coefficient expansion

`CoefficientExpansion.exists_maximalZeroTemperedFace` starts with a nonempty expansion on the minimal split component. The expansion has finitely many leading exponents, their real parts are nonpositive on the closed positive chamber, and each active exponent is a leading exponent minus a sum of positive roots.

The proof applies `exists_maximalZeroPolyhedralFace` to the real parts of the leading exponents and constructs the standard parabolic at the selected point \(H_0\). Its open split chamber maps into the closed minimal chamber. The selected leading exponent vanishes in real part at \(H_0\), which is the regular element of the new split component. Since its restricted real part is nonpositive on the open split chamber, it vanishes on the whole split component. A regrouping retains this restricted exponent, and all its active exponents have nonpositive real part on the open split chamber.

For an active exponent \(\nu=\mu-\eta\) with \(\operatorname{Re}\nu(H_0)=0\), both \(\operatorname{Re}\mu(H_0)\) and \(\eta(H_0)\) vanish by the opposite signs of these summands in the chamber. Every root in the sum \(\eta\) therefore vanishes at \(H_0\). If a direction \(T\) is nonnegative on the roots vanishing at \(H_0\) and strictly positive on at least one of them, the maximal zero face gives \(\operatorname{Re}\mu(T)<0\). Closure induction gives \(\eta(T)\geq 0\), so \(\operatorname{Re}\nu(T)<0\).

This is the sign argument at the maximal zero face in Lemma 4.10 of Langlands, *On the classification of irreducible representations of real algebraic groups* (1973). [Langlands, UBC typeset edition](https://sunsite.ubc.ca/DigitalMathArchive/Langlands/pdf/irred-ps.pdf)
