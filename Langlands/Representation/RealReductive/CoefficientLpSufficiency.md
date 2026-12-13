# The sufficient condition for integrability on the zero group

`CoefficientExpansion.memLp_of_strict_leadingExponents` proves the sufficient
direction of the integrability criterion in the setting of Casselman and Miličić
(1982), §7. It works for every real \(p>0\). It assumes inner type, a minimal
pair, continuity, finite leading exponents, the growth criterion and the strict
inequalities on all noncentral rays. A central character is unnecessary for this
direction. The measure can be any Haar measure for the Borel structure on
\({}^0G\).

The definition `lpShift` subtracts \((1-2/p)\rho\) from each exponent.
If there are positive roots, `exists_simpleRootSum_gap` from
`SquareIntegrableChamberDecay` gives a uniform negative bound for the real parts
of the shifted leading exponents by a positive multiple of the negative sum
of the simple roots. Applying the growth criterion gives
\[
  |f(k_1\exp H k_2)|\le C(1+L)^N\exp(-\varepsilon S-2\rho(H)/p),
\]
where \(L\) is Cartan length and \(S\) is the sum of the simple roots at
\(H\). With no positive roots the zero chamber reduces to the origin and a
compact bound suffices.

On the zero chamber `MinimalChamberWeights` gives \(S\ge\delta L\) for
some \(\delta>0\) and \(\exp(-\rho(H))\le\Xi(\exp H)\). Thus the
\(p\)-th power of the displayed estimate is bounded by a constant times
\(\Xi^2(1+L)^{Np-q}\) for any natural number \(q\), since
\((1+L)^q\exp(-\varepsilon\delta pL)\) is bounded. Choose \(q\) so that
\(q-Np\) reaches the threshold of `xiSquareWeightIntegrable`. The zero chamber
decomposition and compact invariance of both weights give this integrable
majorant on the whole zero group.
