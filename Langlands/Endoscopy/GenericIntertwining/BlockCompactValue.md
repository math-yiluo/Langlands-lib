# Compact adjunction and isometry at the tempered block value

For irreducible tempered blocks over a $p$-adic field, let $P$ be the standard parabolic and $Q$ the pullback of the permuted standard parabolic by the chosen Weyl lift. The two parabolics have a common Levi. Use any invariant positive form $b$ for its inducing representation at zero and integrate the pointwise forms over the maximal compact subgroup with the restriction of an s-finite left invariant ambient measure finite on compact sets.

`regular_adjoint_zero` proves that `regularDirect 0` and `regularReturn 0` are adjoints in these pairings. These are the continued gamma-scaled operators with the specified changes of model on the return side. `regular_isometry` gives equality of pairings on arbitrary pairs of source sections by applying the left inverse identity. Existence of a return presentation follows from tempered holomorphy. No matching of the blocks with their permuted or dual blocks is required here.

## Proof

* `correctedDenominator` multiplies the shifted dual Euler polynomial product by the denominator of the normalized rational family. Both factors are nonzero at zero. Along any entire curve through zero, `regularDirect_meromorphic` clears this denominator and multiplies the coefficients of `commonEntry_expansion` by the shifted direct polynomial product. `regularReturn_meromorphic` uses the permuted curve and transports flat sections in both directions.
* On a common convergence chamber for the two integrals, scale the compact adjunction of `BlockAdjunction` by the gamma product. `balancedDirect_eq`, `balancedOpposite_eq` and `chamberReturn_regular` identify the two entries wherever the normalized presentations are regular. In particular the return comparison includes the sign of the chosen lifts.
* Restrict to $s_i=-i z$ with $i$ the integer index starting at zero. The reflected parameter is obtained by replacing $z$ by $-\bar z$. Nonvanishing of each normalized denominator at zero and the analytic identity theorem give simultaneous regularity on a punctured neighborhood of a chamber point. Flat extensions pull back along the curve. The holomorphic expansions at zero restrict by `HolomorphicEntryAt.comp_parameter`. Now `IsCompactAdjoint.specialize` continues the scalar compact integrals to zero.

## Origin and scope

The fixed representative integral and the comparison problem are those of AGIKMS v3 (arXiv:2410.13504), §1.7, pp. 24–25, Theorem 1.8.1, p. 27, and the reduction in §§2.1–2.3. Arthur, *The Endoscopic Classification of Representations* (2013), §2.3, pp. 82–83, (2.3.8)–(2.3.10) and Proposition 2.3.1 under its induction hypotheses provide context for normalized adjunction. The common-Levi model, cleared denominator, reflection argument and specialization here are derived from the block integral and continuation results. The proof concerns the GL block calculation and uses neither classical local-coefficient assumption (S1′) nor (S2′).
