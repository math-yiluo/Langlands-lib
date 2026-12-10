# Fixed-character coefficient finiteness: proof of `RationalFixedCoefficientFinitenessStatement`

Module: `Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalFixedCoefficientFinitenessProof`,
namespace `Langlands.HarishChandraSchwartz`.

## Result

`Langlands.HarishChandraSchwartz.rationalFixedCoefficientFiniteness :
RationalFixedCoefficientFinitenessStatement.{u, uV}`

The statement is in the module `RationalFixedCoefficientFiniteness` (see
`RationalFixedCoefficientFiniteness.md`). It says: let `F` be a nonarchimedean local field (of
either characteristic), `G` an affine, locally finite type connected reductive group scheme over
`F`, and `s : T → G` a split component, with point image `A_G(F)` (the range of `T(F) → G(F)`).
Give `G(F)` the canonical rational-point topology. Let `mu` be a Haar measure on
`G(F) ⧸ A_G(F)`, `H` a compact open subgroup of `G(F)` and `χ` a continuous unitary character of
`A_G(F)` trivial on `A_G(F) ∩ H`. Then the complex span
`discreteSeriesCentralFixedCoefficientSpace A_G(F) _ mu χ H` of the `H`-bi-invariant coefficient
functions of the discrete-series classes (in the carrier universe `uV`) with central character
`χ` and a nonzero `H`-fixed vector is finite dimensional.

The theorem has the complete closed proposition as its type. The field universe `u` and the
representation-carrier universe `uV` are independent. Positive characteristic, nonsplit and
non-quasi-split groups are included.

## Proof

The Lean term is one application of the reduction
`rationalCuspidalCompactIwasawaFinitenessReduction` (module
`RationalCuspidalCompactIwasawaFinitenessReduction`), whose type is

```
RationalIwasawaCompactExistenceStatement.{u} →
  RationalCuspidalCentralProjectionFiniteStatement.{u} →
  RationalCuspidalFixedCoefficientLiftingStatement.{u, uV} →
  RationalFixedCoefficientFinitenessStatement.{u, uV}
```

to three closed theorems of the Library:

1. `rationalIwasawaCompactExistence : RationalIwasawaCompactExistenceStatement.{u}` (module
   `RationalIwasawaCompactExistenceProof`): every connected reductive `G` over `F` has a maximal
   split torus `i`, a generic cocharacter `ν` and a compact open subgroup `K` of `G(F)` with
   `G(F) = P₀(F) K`, where `P₀(F) = standardParabolicPoints i ν ∅`.
2. `rationalCuspidalCentralProjectionFinite : RationalCuspidalCentralProjectionFiniteStatement.{u}`
   (module `RationalCuspidalCentralProjectionFiniteProof`): Waldspurger's Proposition VIII.4.1
   on the actual rational Schwartz space fixed by such data and a closed matrix representation.
   For a split component, a Haar measure `muA` on `A_G(F)`, a continuous unitary character `χ`
   of `A_G(F)` and a compact open subgroup `H`, the raw image
   `rationalCuspidalCentralLevelImage` of the `H`-bi-invariant cuspidal Schwartz functions under
   the central integral `p_χ(φ)(g) = ∫ χ(a)⁻¹ φ(a g) d muA(a)` equals its complex span
   `rationalCuspidalCentralLevelSpan`, and that span is finite dimensional. Its proof, described
   in `RationalCuspidalCentralProjectionFiniteProof.md`, goes through the degree-zero operator of
   VIII.2 built by induction on the relative semisimple rank.
3. `rationalCuspidalFixedCoefficientLifting : RationalCuspidalFixedCoefficientLiftingStatement.{u, uV}`
   (module `RationalCuspidalFixedCoefficientLiftingProof`): every `H`-bi-invariant coefficient
   of a class in `discreteSeriesCentralFixed` is `p_χ(φ)` for an `H`-bi-invariant cuspidal
   Schwartz function `φ`.

The reduction applies item 1 to `G` and obtains the torus, the chamber and the compact
subgroup. It then chooses a positive-dimensional closed matrix representation and a Haar measure
on `A_G(F)`. At these choices, item 3 puts the coefficient span inside the level image of `p_χ`
at `H`, and item 2 makes that image finite dimensional
(`RationalCuspidalCentralProjectionFiniteStatement.fixedCoefficientFiniteness`, module
`RationalCuspidalCentralStatements`).

## Dependencies

The imported modules `RationalCuspidalCompactIwasawaFinitenessReduction`,
`RationalIwasawaCompactExistenceProof`, `RationalCuspidalFixedCoefficientLiftingProof` and
`RationalCuspidalCentralProjectionFiniteProof` are in the Library. The module `RationalDiscreteSeriesOrbitFinitenessProof`
derives Waldspurger's Theorem VIII.1.2 from this theorem.

## Source

J.-L. Waldspurger, *La formule de Plancherel pour les groupes p-adiques (d'après Harish-Chandra)*,
J. Inst. Math. Jussieu 2 (2003), 235–333, DOI 10.1017/S1474748003000082. The retained original
has literature ID `waldspurger-2003-plancherel` and SHA-256
`4b6a6162cd0b3863703fb2f65d1698f926caf813114917f2084c16e38f2e30f7`. Printed page numbers equal
PDF page numbers plus 234.

The statement is the finiteness step of the proof of Theorem VIII.1.2 in VIII.5 (printed
pp. 331–332). There Waldspurger combines Proposition VIII.4.1 (printed pp. 327–330) with the
inclusion `A₂(G)_χ ⊂ p_χ(°C(G))` of Theorem VIII.4.2 (printed pp. 330–331), taken at the level
`H`. The Lean proof follows that route. The level form of the inclusion is item 3, whose proof
is described in `RationalCuspidalFixedCoefficientLiftingProof.md`.
