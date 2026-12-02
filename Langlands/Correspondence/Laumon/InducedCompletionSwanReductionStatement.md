# Reduction of the Swan conductors of an induced representation at a closed point

Module `Langlands.Correspondence.Laumon.InducedCompletionSwanReductionStatement`, namespace
`Langlands.Henniart.Laumon`.

## Statement

`InducedCompletionSwanReductionStatement` (universes `u` of the curves and `v` of the
representation carrier) is the implication

`LadicSwanInductionStatement.{u, u, v} → InducedRestrictionSwanStatement.{u, u, u, u, u, v, u} →
  CoverPlaceDoubleCosetStatement.{u} → CoverCompletionInvariantsStatement.{u} →
  CoverCompletionSwanStatement.{u, v} → InducedCompletionSwanStatement.{u, v}`.

This module states it and does not prove it. The universes are those at which the proof of
`InducedCompletionSwanStatement.{u, v}` uses the five inputs: the local fields `κ((t))` and their
separable closures, the Galois groups and the index type (the points above `x`) lie in universe
`u`, and the representation carrier in `v`.

## The five inputs

* `LadicSwanInductionStatement` (module `Langlands.Correspondence.Laumon.LadicSwanInduction`):
  `sw(Ind V) = f (sw(V) + (δ + 1 − e) dim V)` for a finite extension `E / K` of local fields of
  positive characteristic (Serre, *Local Fields* (`serre-1979-local-fields`), VI §2,
  Proposition 4 and its corollary, printed pp. 101–102).
* `InducedRestrictionSwanStatement` (module
  `Langlands.Correspondence.Laumon.InducedRestrictionSwan`): Mackey's formula for the restriction
  of an induced representation and additivity of the Swan conductor (Serre, *Linear
  Representations of Finite Groups* (`serre-1977-linear-representations`), §7.3,
  Proposition 22, printed p. 58).
* `CoverPlaceDoubleCosetStatement` (module
  `Langlands.Correspondence.Laumon.CoverPlaceDoubleCoset`): the double cosets of the
  decomposition group at `x` and of `Gal(K(Y)^sep/K(Y))` correspond to the points `y` above `x`,
  with representatives adapted to given completion choices at the points `y`.
* `CoverCompletionInvariantsStatement` (module
  `Langlands.Correspondence.Laumon.CoverCompletionInvariants`): the completion `E_y` of `K(Y)` at
  `y`, inside the separable closure of the completion `F` of `K(X)` at `x`, has ramification
  index `e_y`, residue degree `[κ(y) : κ(x)]` and different exponent `δ_y` over `F` (Serre,
  *Local Fields*, II §3, Theorem 1, and III §4, Proposition 10, printed p. 52).
* `CoverCompletionSwanStatement` (module
  `Langlands.Correspondence.Laumon.CoverCompletionSwan`): the Swan conductor computed through
  `E_y` is the one computed through a completion choice at `y`.

## How they combine

Write `G = Gal(K(X)^sep/K(X))`, `D` the decomposition group of the place of `cx`, `H` the image
of `Gal(K(Y)^sep/K(Y))`, `φ` the isomorphism of the datum of `cx` from `Gal(F^sep/F)` onto `D`,
and `s_y` the representatives of the double cosets given by `CoverPlaceDoubleCosetStatement`
(with the completion choices `cy y` of the target). By `InducedRestrictionSwanStatement`,
`sw_x(Ind A)` is the sum over the points `y` above `x` of the Swan conductors along `φ⁻¹` of
`Ind_{D_y}^D A^{s_y}`, `D_y = D ∩ s_y H s_y⁻¹`. Under `φ`, `D_y` is the absolute Galois group of
`E_y = pointCoverCompletionField cx τ s_y`, so this summand is the Swan conductor over `F` of
the representation induced from `E_y`. `LadicSwanInductionStatement` for `E_y / F` writes it as
`f(E_y/F) (sw_{E_y}(A) + (δ + 1 − e(E_y/F)) dim A)`. `CoverCompletionInvariantsStatement`
identifies `e(E_y/F) = e_y`, `f(E_y/F) deg x = deg y` and `δ = δ_y`, and
`CoverCompletionSwanStatement` identifies `sw_{E_y}(A)` with `sw_y(A)` computed with `cy y`.
Multiplying by `deg x` gives the summand `deg y (sw_y(A) + (δ_y + 1 − e_y) dim A)` of
`InducedCompletionSwanStatement`. This is the finite-field, ℓ-adic analogue of the comparison
of the local terms at `x` and at the points above it in Raynaud's proof of the
Grothendieck–Ogg–Shafarevich formula (Séminaire Bourbaki 286
(`raynaud-1965-bourbaki-286-euler-poincare`), §4, proof of Lemme 1, printed p. 134). Raynaud
treats constructible ℓ-torsion sheaves on curves over an algebraically closed field, where the
residue degrees are one; the local correction `d(K'/K) + 1 − [K' : K]` for a direct image that
his Lemme 1 invokes is §1, Proposition 1 (c), printed p. 131, the case `f = 1` of
`δ + 1 − e`. Over a finite field the residue degree enters through the weights `deg y`, by the
identity `f(E_y/F) deg x = deg y` of `CoverCompletionInvariantsStatement`.
