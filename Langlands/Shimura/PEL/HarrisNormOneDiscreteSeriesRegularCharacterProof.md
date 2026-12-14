# Regular characters of Harris discrete series

`harrisNormOneDiscreteSeriesRegularCharacter` proves
`HarrisNormOneDiscreteSeriesRegularCharacterStatement` for every datum `D`
and system of signature charts `C`. Given a Haar measure on the norm-one
group and a Harris discrete series with central character \(\chi^{-1}\),
it supplies a character function on the full group.

The proof applies `harrisNormOneRegularCharacterReduction D C` to
`Langlands.Archimedean.harishChandraRegularCharacter`. Both model spaces
in the general theorem use the real matrix Lie algebra of the norm-one
group, so the four universe levels specialize to `u, u, w, h`.

The reduction restricts the representation to the norm-one group and
applies regularity there. It extends the resulting function by
\(\chi^{-1}\) on the central scalar factor. Normalization sends regular
semisimple elements to Harish-Chandra regular elements, giving continuity
on the required locus. The extension has the prescribed central covariance
and agrees with the original function on the norm-one group. Restricting
each test function to that group therefore gives integrability of its
product with the character and identifies the integral with the trace of
the trace-class integrated operator.
