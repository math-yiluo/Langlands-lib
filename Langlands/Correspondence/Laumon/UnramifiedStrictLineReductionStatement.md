# The unramified line on the strict charts: the reduction to the line on points

The module `Langlands.Correspondence.Laumon.UnramifiedStrictLineReductionStatement` states one
implication, `UnramifiedStrictLineReductionStatement`, and does not prove it.

Sources: Laumon (1987), (2.1.2) and Remarque (2.1.2.1), printed p. 152, and (2.5.2), printed
p. 165; Henniart (1988), §4.3; the paragraph S4 of §2 of the design note
`notes/henniart/laumon-local-fourier-weil-conjectures-design.md`.

## Statement

`UnramifiedStrictLineReductionStatement`: the three statements

- `UnramifiedLineGeometricTrivialStatement` (the unramified line becomes trivial over every
  separably closed field),
- `UnramifiedLineResidueScalarStatement` (on the strict residue field `k̄`, the residue
  automorphism of `σ'` acts on the trivialized line by `χ(σ')` in degree zero), both in
  `Langlands.Correspondence.Laumon.UnramifiedLineGeometricPointStatement`, and
- `PointUnitScalarStatement` (`Langlands.Correspondence.Laumon.PointUnitScalarStatement`: an
  endomorphism of the unit on a point that acts by a scalar in degree zero acts by that scalar on
  every stalk cohomology module of every complex)

imply `UnramifiedStrictLineStatement` (`Langlands.Correspondence.Laumon.VanishingBaseLineReductionStatement`),
all in the same universe `u`.

## How the inputs enter

`UnramifiedStrictLineStatement` has three parts, for a finite field `k`, a prime `ℓ`, an
unramified character `χ` and `L = unramifiedLineComplex ℓ χ`.

1. Dualizability of `L` uses none of the inputs: `L` is the complex in degree zero of a lisse sheaf,
   whose underlying module object is locally free (`isDualizable_singleFunctor_obj_of_isLocallyFree`
   in `Langlands.AlgebraicGeometry.ProEtaleLisseCohomologyDualizable`).
2. On a chart `f : X ⟶ Spec (endRing k)`, the strict chart maps to `Spec k` through the spectrum of
   the constant field `endConstants k` of the strict henselization, an algebraically closed field
   (`isAlgClosed_endConstants`). The pullback `strictBaseLine f Λ L` is therefore a pullback of the
   pullback of `L` to that field, which is trivial by `UnramifiedLineGeometricTrivialStatement`.
3. Pulling the scalar `specialBaseLineActionScalar` back to the lift `x` of a rational point
   (`rationalStrictChartPoint`), for which `x ≫ s_σ = Spec τ ≫ x` with `τ` the residue automorphism
   of `σ` (`rationalStrictChartPoint_galois`), gives the descent datum of the line pulled back to
   `Spec k̄` for the automorphism `Spec τ`, carried to the unit (`pullbackTransportScalar`). By
   `UnramifiedLineResidueScalarStatement` it acts in degree zero by `χ(σ')`, and by
   `PointUnitScalarStatement` it then acts by `χ(σ')` on every stalk cohomology module of every
   complex on the point, in particular on the pullback of `C`; the pullback of the endomorphism
   `C ≅ C ⊗ 𝟙 ⟶ C ⊗ 𝟙 ≅ C` is the corresponding endomorphism of the pulled-back complex by
   monoidality of pullback.
