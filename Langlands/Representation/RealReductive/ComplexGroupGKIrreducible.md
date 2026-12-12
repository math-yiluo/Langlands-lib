# Irreducibility and admissibility of the `(𝔤𝔩_n(ℂ), U(n))`-module of a unitary representation

Module: `Langlands.Representation.RealReductive.ComplexGroupGKIrreducible`, namespace
`Langlands.RealReductive.ComplexGroupGK`.

## Results

* `hilbert P`: `P` as a `HilbertRepresentation` of `GL_n(ℂ)`.
* `comparison`: the Library's `complexGroupHarishChandraComparison`, applied to
  `R = complexMatrixGroup n`, `V = hilbert P` and `U = id`, with the coordinates of
  `complexGeneralLinearCoordinates` and the Harish-Chandra module
  `(harishChandraKAction, harishChandraLieAction)` of `isHarishChandraModuleOf_harishChandra`.
  It records:
  * `K = (compactInvolution n).unitary`;
  * admissibility of `P`;
  * irreducibility of the Harish-Chandra module, by `isTopologicallyIrreducibleLC_iff_isIrreducibleGKModule`;
  * the identification `E` of the Harish-Chandra space with the `U(n)`-finite vectors of `P`,
    which is the identity on vectors and intertwines the actions.
* `exists_unitaryUnit_eq`: every point of the maximal compact subgroup is `unitaryUnit k'`.
* `isIrreducible`: `(kRep P, gkLie P)` is an irreducible `(𝔤𝔩_n(ℂ), U(n))`-module. A subspace
  stable under `kRep P` and `gkLie P` pulls back under `E` to a subspace stable under the
  Harish-Chandra module, which is `0` or everything.
* `isAdmissible`: `kRep P` is admissible. Let `τ` be a continuous representation of `U(n)`. An
  intertwiner from `τ` to `kRep P`, composed with the inclusion into `P`, is an intertwiner from
  `τ ∘ φ` to `P` on the maximal compact subgroup, where `φ k = matrixOf k`. These form a
  finite-dimensional space.

## Provenance

Admissibility of unitary irreducible representations is A. W. Knapp, *Representation Theory of
Semisimple Groups* (1986), Chapter VIII, Theorem 8.1, printed p. 205, used through the Library's
comparison theorem. The detection of irreducibility by the Harish-Chandra module is Knapp,
Corollary 8.11, used through `isTopologicallyIrreducibleLC_iff_isIrreducibleGKModule`. The
transport to `(kRep P, gkLie P)` is derived.
