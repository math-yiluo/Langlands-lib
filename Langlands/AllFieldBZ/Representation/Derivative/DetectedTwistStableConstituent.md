# A twist-stable constituent of multiplicity one in a normalized product

Module `Langlands.AllFieldBZ.Representation.Derivative.DetectedTwistStableConstituent`,
namespace `Langlands.AllFieldBZ.Derivative`. `F : LocalFieldPackage.{uF}` is a nonarchimedean
local field of any characteristic with topological data `T`.

## Main result

`exists_twistStable_constituent T hI hn B` assumes
`hI : GeneralLinearHighestDerivativeIrreducibility.{uF, uV} F T` (the first assertion of
Zelevinsky 1980, Theorem 8.1: highest positive derivatives of irreducible representations are
irreducible; stated in
`Langlands.AllFieldBZ.Representation.Derivative.GeneralLinearHighestDerivativeIrreducibilityStatement`
and not proved there). For `n > 0`, a block shape `B` of `n`, and irreducible smooth
representations `π i` of `GL_(B.size i)(F)` on spaces in `Type uV`, let
`P = (T.normalizedProductInductionFunctor B).obj π` be their normalized parabolic induction.
It proves that there is a smooth representation `D` of `GL_n(F)` (in `Type (max uF uV)`) with

1. `D.IsIrreducible`;
2. `HasJordanHolderMultiplicity P.obj D.obj 1`: `D` occurs exactly once as a Jordan–Hölder
   constituent of `P`;
3. for every smooth character `η` of `Fˣ` (`Induction.SmoothCharacter ℂ F.Carrierˣ`): if the
   twist of `P` by `η ∘ det` (`SmoothRep.twistFunctor (determinantCharacter T η n) _`) is
   isomorphic to `P`, then the twist of `D` by `η ∘ det` is equivalent to `D` as a
   representation.

The same `D` works for every `η`. No admissibility or unitarity hypothesis is placed on the
`π i`.

## Auxiliary results

- `generalLinear_zero_eq_one`: `GL_0` over any commutative ring is trivial.
- `isSubquotient_of_finrank_eq_one_of_nontrivial T L E`: a one-dimensional smooth
  representation `L` of `GL_0(F)` embeds into every nonzero `E`, so it is a subquotient of `E`:
  `GL_0` acts trivially on both, so any linear embedding of the line `L` onto the span of a
  nonzero vector of `E` intertwines.

## Proof of the main result

1. A nontrivial unitary additive character `ψ` of `F` exists
   (`HarmonicAnalysis.nonempty_unitaryAdditiveCharacter`).
2. `P` has a tower of highest derivatives (`HighestDerivativeTower.normalizedProduct` with
   `HighestDerivativeTower.of_isIrreducible`, using `hI`; `B` has at least one block since
   `n > 0`).
3. `HighestDerivativeTower.exists_functor` turns the tower into a functor `J` to
   representations of `GL_0(F)` that maps short exact sequences to short exact sequences, with
   `Module.finrank ℂ (J.obj P) = 1`, and with `J` of a twist by `η ∘ det` linearly equivalent
   to `J` of the representation.
4. `P` has finite length (`Langlands.AllFieldBZ.Classification.irreducibleProductFiniteLength`),
   and `J.obj P` is irreducible since it is one-dimensional. The detected constituent of
   `Langlands.Representation.Filtration.ExactFunctorDetectedConstituent` gives an irreducible
   subquotient `D` of `P` with `J.obj D ≠ 0`, unique up to equivalence among irreducible
   subquotients of `P` with nonzero image.
5. Multiplicity one: `J.obj P` is a subquotient of `J.obj D` (by the auxiliary result) and has
   multiplicity one in itself, so `SmoothRep.multiplicity_one_of_exactImage` gives
   multiplicity one of `D` in `P`.
6. Twist stability: twisting is exact and preserves irreducibility
   (`SmoothRep.isIrreducible_twist_iff`), so the twist of `D` is an irreducible subquotient of
   the twist of `P`, hence of `P` by the given isomorphism. Its image under `J` is linearly
   equivalent to `J.obj D`, so nonzero. Uniqueness of the detected constituent identifies the
   twist of `D` with `D`.

## Relation to the literature

This is the mechanism of Zelevinsky 1980, Proposition 8.4 (printed p.196): highest derivatives
detect a constituent of a product of irreducible representations with multiplicity one. The
source identifies that constituent through its multisegment label; here it is characterized only
as the unique irreducible subquotient not killed by the composite of highest derivatives, which
is enough to see that it is stable under any twist that preserves the product. The Lean route
above is the proof; the citation supplies no step of it.
