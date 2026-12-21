# A defining cocharacter on the torus of the twisted centralizer

`Langlands.Endoscopy.Weighted.diagramCentralizerFace` proves
[`DiagramCentralizerFaceStatement`](DiagramCentralizerFace.md). Write
\(p:Q\to G\) for the generic parabolic, \(m:M\to G\) for the Levi inclusion,
\(i:D\to G\) for the connected fixed group of \(\alpha=\operatorname{Ad}(\eta)\),
and \(t:T_*\to D\) for the maximal torus of the given `CentralizerModel`.
The proof first constructs an invariant cocharacter \(\xi\) of \(G\) with
\(P_G(\xi)=\operatorname{im}p\) and \(Z_G(\xi)=\operatorname{im}m\). It then
factors \(\xi\) through \(i\circ t\). Images and inverse images throughout
are those of subgroup functors on all test schemes.

## The generic pair

In `generic_face`, base change of `T.parabolic` and `T.isLevi` gives the
parabolic \(p\) and a Levi inclusion \(l:M_g\to Q\) from the generic fibre
of the Levi model. The identity `T.factor` and the generic compatibility
of `T.inclusion` give \(p\circ l=m\circ e\), where
\(e:M_g\xrightarrow{\sim}M\) is `T.levi.genericIso`.
`FixedLeviCentralizerProof.exists_cocharacter_of_relative` supplies a
cocharacter \(\psi\) defining this pair. By `SubgroupFunctor.range_iso_comp`
its centralizer is exactly the range of \(m\).

Write \(\eta=x\delta\) with \(x\in M(F)\). On \(Q\) the generic fibre of
`T.actP` followed by conjugation by \(l(e^{-1}x)\) intertwines with
\(\alpha\) through \(p\). This follows from `T.preservesP` and naturality
of conjugation. Likewise `T.preserves` gives
\(\alpha\circ m=m\circ\beta\), with \(\beta=\) `P.leviAdjoint`.
For the positive exponent \(n\) from `P.finite`,
`CentralizerModelReduction.adjoint_pow_eq_one` gives \(\alpha^n=1\).

## Summing in one split torus

`DiagramCentralizerFace.invariant_cocharacter` adapts the orbit argument of
[the fixed Levi proof](FixedLeviCentralizerProof.md). By induction using the
two intertwining identities, the translates \(\psi_r=\alpha^r\circ\psi\)
all have the same parabolic and centralizer. Choose a maximal split torus
\(a:A\to G\) through \(\psi\) by `cocharacterMaximalSplitTorus`.
It centralizes \(\psi\), so it lies in \(M\). Each \(\psi_r\) lies in its
own centralizer \(M\) and is central there. Thus
`exists_cocharacter_of_isCentral` gives \(\nu_r\in X_*(A)\) with
\(a\circ\nu_r=\psi_r\). This argument does not require \(A\) to be stable
under \(\alpha\).

Take \(\xi=a\circ\sum_{r=0}^{n-1}\nu_r\). By `sum_comp_shift`, applying
\(\alpha\) shifts the summation by one. The end terms agree because
\(\alpha^n=1\) and \(a\) is a monomorphism. The lemma
[`SimultaneousTransfer.LeviCentralizerProof.sum_parabolic`](../SimultaneousTransfer/LeviCentralizer.md)
preserves the specified parabolic. Indeed, for each root the pairings are
all nonnegative or all strictly negative, and the nonempty sum has the same
sign condition. For the centralizer, `centralizer_sum_le` bounds
\(Z_G(\xi)\) by \(Z_G(\psi_0)\), and `le_centralizer_sum` gives the reverse
inclusion since \(M\) centralizes every summand. This works also for \(M=G\).

## Restriction to the given model

Since \(\mathbb G_m\) is connected, `exists_lift_of_isConnectedFixed`
factors \(\xi=i\circ\chi\) through \(D\). The group \(D\) is connected
reductive by the generic fibre of `C.model`. Its inclusion \(i\) is closed
as the composite of the identity component inclusion and the inclusion of
the fixed group. Hence `Dynamic.parabolic_eq_comap_of_isClosedSubgroup`
and `Dynamic.centralizer_eq_comap_of_mono` give
\[
 P_D(\chi)=i^{-1}(\operatorname{im}p),\qquad
 Z_D(\chi)=i^{-1}(\operatorname{im}m).
\]
By `C.inLevi`, \(i\circ t\) lands in \(Z_G(\xi)\). Thus \(t\) centralizes
\(\chi\). In `factor_torus`, symmetry of centralization and
`maximalTorusCentralizer` put \(\chi\) in \(Z_D(T_*)=T_*\), yielding
\(\nu\in X_*(T_*)\) with \(t\circ\nu=\chi\). This choice precedes any
choice of a presentation of the connected fixed subgroup in \(M\).

## Every compatible Levi presentation

Let \(k:L\to M\) present the connected fixed group of \(\beta\), and let
\(i\circ f=m\circ k\). In `represents`, \(k\) is a monomorphism as an
open immersion followed by a representing monomorphism. Consequently
\(f\) is monic, and its range lies in \(Z_D(\chi)\) by the inverse image
formula. For the converse, let \(z:H\to D\) be
`Dynamic.Affine.centralizerHom χ`. Its source is connected by
`DynamicBaseConnected.connectedSpace_centralizer`. Lift \(i\circ z\) to
\(g:H\to M\) by the same formula. Since \(\alpha\circ i=i\), cancelling
\(m\) gives \(\beta\circ g=g\). Connectedness now gives \(u:H\to L\) with
\(k\circ u=g\). Cancelling \(i\) gives \(f\circ u=z\), proving the reverse
inclusion and hence representability by \(f\).
