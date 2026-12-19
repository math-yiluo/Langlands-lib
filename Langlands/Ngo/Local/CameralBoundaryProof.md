# The boundary, integral sections and the full centre

`Langlands.Ngo.Local.cameralBoundary` proves
[`CameralBoundaryStatement`](CameralBoundary.md). In the cocharacter
coinvariants \(Y_I\), three sets coincide. They are the image of the
boundary \(\delta\) transported by \(e\), the classes of the loops
of all integral sections, and the classes of integral central characters
restricted to the generic fibre.

In Ngô, *Le lemme fondamental pour les algèbres de Lie*, the exact
sequence after (3.9.1) on p. 50 describes the component group of the
local Picard as a cokernel. The proof of Proposition 3.9.7 on p. 53
identifies the image to quotient out with the image of the centre.
The theorem here proves this image comparison given the boundary
evaluation, the loop comparison on constant sections, component
surjectivity for these sections and the cameral class hypotheses.
The source is `ngo-2010-fundamental-lemma-published`, SHA-256
`63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`.

## Representatives of reduction components

`constantCentreReduction` supplies the surjectivity hypothesis for
the diagonalizable centre with character group \(X/Q\). The quotient
\(X/Q\) is finitely generated, so the diagonalizable group is locally
of finite type. Apply [`centralReduction`](CentralReductionProof.md)
to the map from the constant centre on the characteristic base, using
surjectivity on geometric components at the closed parameter.
Precomposing by `centrePoint` preserves surjectivity.

## Comparing the images

For a character \(\chi\) over \(K\), `constant_generic` compares two
ways to view it on the punctured disc.
[`weilCentre_natural`](WeilCentreProof.md) reduces the comparison
to equality of the constant Laurent series
with the image of the constant power series. The boundary evaluation
hypothesis and the formula for the loop comparison therefore give
\[
  e(\delta(\mathrm{red}(\mathrm{sec}(\chi)))) =
    f(\mathrm{res}(\mathrm{weilCentre}(\iota\circ\chi))),
\]
where \(\iota\) embeds \(K^\times\) into \(K[[t]]^\times\) as
constants. Since \(\mathrm{red}\circ\mathrm{sec}\) is surjective,
the left side runs through the transported boundary image. Every
element of this image therefore comes from an integral central character.

Conversely, for an arbitrary integral
central character \(\psi\), take \(\chi\) to be its constant coefficient.
The integral characters \(\iota\circ\chi\) and \(\psi\) have the same reduction.
The hypothesis `HasCameralClass` for each generic point gives the
coordinate formula required of \(f\) in
[`CameralCentreFormula`](CameralCentre.md). Its central formula computes
both classes by applying `centreToCoinvariants` to the component of
that common reduction. This proves equality with the transported
boundary image.

Finally every integral section has class given by the boundary formula,
and the sections indexed by \(\chi\) already represent all components.
This identifies the classes of all integral sections with that same
image.
