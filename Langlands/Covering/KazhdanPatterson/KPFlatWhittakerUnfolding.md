# The unfolding of the Whittaker coefficient for the members of a flat family

This module extends the unfolding of the Whittaker coefficient of the Kazhdan–Patterson Eisenstein
series (`kpEisensteinWhittakerUnfolding`) from sections \(f \in \mathcal F_0(\omega)\) to the members
\(F(\nu)\) of the flat family through such a section, in the range of absolute convergence
`kpEisensteinConvergenceSet l`. It also records that flat deformation commutes with sums of left
translates by the rational Borel subgroup.

Notation: \(\widetilde G\) is a group with a homomorphism \(p : \widetilde G \to \mathrm{GL}_r(\mathbb A_K)\)
and a homomorphism \(s : \mathrm{GL}_r(K) \to \widetilde G\); `U` is a family of unipotent lifts
(`UnipotentLiftFamily p s`); \(w_0\) is the longest permutation `Fin.revPerm`; for coordinates
\(Y\) of \(N(\mathbb A_K)\) (the positions \(i<j\)), \(\tilde n(Y)\) is
`borelUnipotentLift U (weylInversionMatrix w₀ Y)`; and \(\psi\) is a character of \(\mathbb A_K\).

## The Jacquet integrand

`kpJacquetIntegrand U ψ f η Y` is
\[
f\bigl(\eta\, s(P_{w_0})^{-1}\, \tilde n(Y)\bigr)\,
\overline{\psi}\Bigl(\sum_i Y_{i,i+1}\Bigr),
\]
written in Lean as `f (η * (s (permGL K w₀))⁻¹ * ñ(Y)) * ψ (-simpleRootEntrySum (weylInversionMatrix w₀ Y))`.
`kpPlaceSetWhittakerIntegral_eq_setIntegral` states that `kpPlaceSetWhittakerIntegral U μ ψ G f η` is
by definition its integral over \(\{Y : \tilde n(Y) \in G\}\) for the product measure
`Measure.pi fun _ => μ`.

## Rational Borel translates

- `diagonalMatrixUnits_mem_singletons_parabolic`: the diagonal matrix of \(t \in (K^\times)^r\) lies in
  the rational Borel subgroup `(BlockShape.singletons r).parabolic K`.
- `flatBorelFamily_eq_tsum_rational_borel_mul`: let \(s\) satisfy \(p(s(\gamma)) = \gamma\) in
  \(\mathrm{GL}_r(\mathbb A_K)\) for all \(\gamma \in \mathrm{GL}_r(K)\), and let \((\gamma_i)_{i \in \iota}\) be
  elements of the rational Borel subgroup. If \(f_0(g) = \sum'_i f(s(\gamma_i)\, g)\) at a point \(g\),
  then for every \(\nu \in \mathbb C^r\)
  \[
  f_{0,\nu}(g) = \sum'_i f_\nu\bigl(s(\gamma_i)\, g\bigr),
  \]
  where \(f_{0,\nu}\) and \(f_\nu\) are `flatBorelFamily p f₀ ν` and `flatBorelFamily p f ν`. Here
  \(\sum'\) is `tsum`, and no summability is assumed. Proof: both flat families multiply by the
  Iwasawa height character at \(\nu\) (`flatBorelFamily_eq_borelIwasawaHeightCharacter`), which is
  invariant under left multiplication by the rational Borel subgroup
  (`borelIwasawaHeightCharacter_rational_mul`); the height of \(p(g)\) is then pulled into the sum
  by `tsum_mul_left`, which holds without summability in \(\mathbb C\).

## The Whittaker coefficient of a flat family member

`kpBorelWhittakerCoefficient_kpEisensteinSeries_flatBorelFamily`. Setting: the restricted product
cover `D` of \(\mathrm{GL}_r(\mathbb A_K)\) with a finite coefficient group \(A\), \(a^n = 1\) on \(A\), the
compact quotient \(\mathbb A_K / K\), the lift \(\sigma\) of \(\mathrm{GL}_r(K)\), and the unipotent lift
family `kpNumberFieldUnipotentLiftFamily`. Hypotheses: \(\omega\) satisfies
`IsKPEisensteinCharacter D c σ ε ω` with real exponent \(l\) (`IsKPEisensteinExponent`),
\(f \in\) `kpEisensteinSections D c σ hOpen hπ hA hσ ω`, \(F\) is a flat family through \(f\)
(`IsFlatBorelFamily`), \(\nu \in\) `kpEisensteinConvergenceSet l`, \(\mu\) is a Haar measure on
\(\mathbb A_K\) of covolume one (`IsCovolumeOneAdeleHaar`), and \(\psi\) is continuous, trivial on \(K\)
and nontrivial. Conclusions:

1. \(Y \mapsto F(\nu)\bigl(\sigma(P_{w_0})^{-1}\, \tilde n(Y)\bigr)\) is integrable for
   `Measure.pi fun _ => μ`;
2. the Whittaker coefficient at \(1\) of the Eisenstein series of \(F(\nu)\) is the Jacquet integral:
   \[
   \texttt{borelWhittakerCoefficient}\;U\;\psi\;E(\cdot, F(\nu))\;(1)
   = \int \texttt{kpJacquetIntegrand}\;U\;\psi\;(F(\nu))\;1\;(Y)\,dY.
   \]

Proof. Item 1 is the case \(w = w_0\), \(g = 1\) of the integrability statement of
`kpBorelConstantTerm_kpEisensteinSeries_flatBorelFamily`. For item 2 the flat family is replaced by
`flatBorelFamily` (`IsFlatBorelFamily.eq_flatBorelFamily`), and
`borelWhittakerCoefficient_genuineEisensteinSeries` is applied to \(F(\nu)\) with the inputs used in
`kpBorelConstantTerm_kpEisensteinSeries_flatBorelFamily`: continuity of \(F(\nu)\)
(`continuous_flatBorelFamily`), invariance under the lifted rational Borel subgroup
(`flatBorelFamily_rational_borel_mul`), invariance under the unipotent lifts
(`isBorelInducedLaw_of_isFlatBorelFamily`), the summable majorants of the Eisenstein terms
(`hasSummableBorelMajorants_flatBorelFamily`), and the continuous unipotent splitting
`borelUnipotentSplitting` of `kpEisensteinWhittakerUnfolding`. The resulting integrand
`borelIntertwiningIntegrand U w₀ (F ν) 1 Y` times the character agrees pointwise with
`kpJacquetIntegrand U ψ (F ν) 1 Y`.
