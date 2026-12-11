# Proof of the elementary trace for unramified unitary similitude groups

`Langlands.BaseChange.Unitary.unramifiedSimilitudeElementaryTrace` proves
`Langlands.BaseChange.Unitary.UnramifiedSimilitudeElementaryTrace p KF JF ρ hρ` of the
module `Langlands.BaseChange.Unitary.SimilitudeElementaryTrace` for all values of its
parameters. The parameters are a characteristic-zero nonarchimedean local field `F`,
`n ≠ 0`, an unramified similitude datum `D`, a parameter
`p : SimilitudeElementaryParameter D`, levels `KF JF` of the base similitude group, and an
admissible representation `ρ`. The proof adds no hypotheses.

## Proof

Assume `IsElementaryTraceLevel KF JF N M Nbar t 1`, where `N`, `M` and `Nbar` are the
standard radical, Levi and opposite radical of the shape `p.base.shape` and `t` is
`p.base.t`. Assume also that the support `elementarySupport KF M t 1` is open.

- `Langlands.Jacquet.elementaryTraceStatement`, the general elementary trace of the module
  `Langlands.Representation.Jacquet.ElementaryTraceProof`, applies to the normalized Haar
  measure `D.base.normalizedHaar` and the central element `p.base.centralLevi`. It gives the
  finite dimension of the `KF ∩ M`-fixed Jacquet coinvariants, and the equality of
  `Character.distribution` of the elementary function with
  `elementaryTraceDensity N M _ _ t` times the trace of `elementaryJacquetAction`.
- `SimilitudeModel.elementaryTraceDensity_centralLevi` of the module
  `Langlands.BaseChange.Unitary.SimilitudeRadicalModulus` identifies that density with
  `p.base.rootDensity`. This gives the second conjunct, and rewriting the third conjunct with
  it gives the trace identity of the statement.

## Provenance

This is the ordinary case of Proposition 4 of J.-P. Labesse, *Fonctions élémentaires et
lemme fondamental pour le changement de base stable*, Duke Math. J. 61 (1990), §3, p. 522,
for unramified unitary similitude groups. The general trace formula and the density
computation are described in `ElementaryTraceReduction.md` and
`SimilitudeRadicalModulus.md`.
