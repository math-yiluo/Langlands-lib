# The regular unit identity for unramified unitary similitude groups

`UnramifiedSimilitudeRegularUnitFundamentalLemma`
(`Langlands.BaseChange.Unitary.SimilitudeRegularFundamentalLemma`) states, for every
`UnramifiedSimilitudeDatum D` over a nonarchimedean local field \(F\) of characteristic zero and
rank \(n\ge 1\), the regular stable matching `RegularStableMatching D D.base.sphericalUnit
D.upper.sphericalUnit` of the units of the two spherical Hecke algebras: R. E. Kottwitz, *Base
change for unit elements of Hecke algebras*, Compositio Math. 60 (1986), §4, printed
pp. 249–250, and J. Arthur and L. Clozel, *Simple algebras, base change, and the advanced theory
of the trace formula*, Ch. I, §5, pp. 48–49.

## Statements

- `unramifiedSimilitudeRegularUnitFundamentalLemma`: a proof of
  `UnramifiedSimilitudeRegularUnitFundamentalLemma` in all universes, for every \(F\) and
  \(n\) as above.

## Proof

Fix \(D\). The proof splits on whether the coefficient algebra `D.base.M` is a field.

- If it is, `UnramifiedSimilitudeDatum.regularUnitMatching_of_field`
  (`Langlands.BaseChange.Unitary.SimilitudeFieldUnitMatching`) applies. Its only hypothesis
  besides the field condition is the existence, for each regular semisimple \(\gamma\), of finite
  representative families for the stable class of \(\gamma\) and for the twisted classes of norm
  \(\gamma\). These are the last two clauses of the regular class description
  `UnramifiedSimilitudeRegularClassDescription D`
  (`Langlands.BaseChange.Unitary.SimilitudeRegularClasses`) at \(\gamma\), which
  `unramifiedSimilitudeRegularClassDescription`
  (`Langlands.BaseChange.Unitary.SimilitudeRegularClassDescription`) proves for every datum.
- If it is not, the coefficients split (`isSplit_iff_not_isField`), and the unit matching is the
  second component of `unramifiedSimilitudeSplitRegularFundamentalLemma`
  (`Langlands.BaseChange.Unitary.SimilitudeSplitRegularFundamentalLemmaProof`).
