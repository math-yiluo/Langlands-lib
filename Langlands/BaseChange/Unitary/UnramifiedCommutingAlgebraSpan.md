# Normalized self-intertwiners span the commuting algebra

This file states the proposition
`Langlands.BaseChange.Unitary.PrincipalSeries.UnramifiedUnitaryCommutingAlgebraSpan`
and does not prove it.

## Statement

For a `RationalBorelModel` with a `RationalRootModel` for `R` and every unitary unramified
character \(\chi\): if \(A\) assigns to each Weyl element an equivariant endomorphism of
\(I(\chi)\) such that \(A(w)\) is a normalized self-intertwiner for \(w\) (in the sense of
`IsNormalizedSelfIntertwiner`, see
[SimilitudeUnitaryIrreducibility](SimilitudeUnitaryIrreducibility.md)) for every \(w\) in the
stabilizer \(W_\chi\), then the complex span of \(\{A(w) : w\in W_\chi\}\) is the whole space
of equivariant endomorphisms of \(I(\chi)\).

## Source

Keys, *Reducibility of unramified unitary principal series and class-1 representations*,
Math. Ann. 260 (1982), §2, p. 398: "By a theorem of Harish-Chandra, the operators
\(\{\mathcal A(w,\lambda)\mid w\in W_\lambda\}\) span the commuting algebra \(C(\lambda)\) of
\(\operatorname{Ind}\lambda\), for \(\lambda\) unitary." On p. 399 Keys combines this with
Silberger's theorem that \(\dim C(\lambda)=(W_\lambda:W')\). The underlying bound
\(\dim C(\lambda)\le|W_\lambda|\) comes from Frobenius reciprocity and the Jacquet module of
the principal series.
