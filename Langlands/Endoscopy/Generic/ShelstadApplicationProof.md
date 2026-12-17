# From spectral normalization to the continuous conjecture

`Langlands.Endoscopy.Generic.continuousConjecture_of_spectral_ratios`
proves `ShelstadApplicationStatement` for a fixed Whittaker datum $w$.
It gives the conclusion of Conjecture D.1.1 in Atobe–Gan–Ichino–Kaletha–
Mínguez–Shin, Appendix D.1, p. 180, under the stated spectral and packet
hypotheses.

Use `DerivativeSmoothVectors.representation` for every member, with the
topology of iterated Lie derivatives. For the same subgroup `w.U` and
character `w.χ`, `isGeneric_iff_continuousFunctional` turns genericity of
the supplied basepoint into a nonzero continuous Whittaker functional.
In the opposite direction it turns any such functional into the
`Archimedean.IsGeneric` hypothesis needed to apply the normalization
$\Delta(x,a)=1$.

Apply `shelstad` with the surjection $q=C.\mathrm{proj}\circ t$ from
representatives to the component group. Its last conclusion applies to
the representations `d.ρ` by the given equivalences with the rebased
lines. Their characters are `d.value` by definition. Thus the resulting
`ContinuousStrong` says exactly that the specified packet has a unique
$w$-generic member and its trace is one on the whole component group.
This is `ContinuousConjecture` for the given pairing.
