# The connected Aubert functor and opposite parabolic induction

Module `Langlands.Representation.Aubert.General.RationalAubertOppositeInduction`,
namespace `Langlands.Aubert.General.RationalPointFamily`.

## Source

Atobe, Gan, Ichino, Kaletha, Mínguez, Shin, *Local intertwining relations and
co-tempered A-packets of classical groups*, arXiv:2410.13504v3, Appendix B,
Theorem B.2.3 (printed pp. 158–159). Its part (5) says: for a parabolic subgroup
`P` with Levi component `M` and opposite parabolic `P̄`, and for `π ∈ Rep(M)` of finite
length, the Aubert dual of `Ind_P^G(π)` is isomorphic to `Ind_{P̄}^G(π̂)`. The paper
proves (5) by citing Bernstein's notes *Representations of p-adic groups*, Theorem 31(4),
and its part (4) (the Aubert dual of `π̂` is isomorphic to `π`) by citing Aubert,
*Dualité dans le groupe de Grothendieck de la catégorie des représentations lisses de
longueur finie d'un groupe réductif p-adique*, Corollaire 3.9.

## Setting

`k` is a nonarchimedean local field, `G` a connected reductive group scheme over `k`
(`hG : IsConnectedReductive G`), `i : T → G` a maximal split torus, `ν` a generic
cocharacter, and `G(k) = RationalPoint k G.X` carries the topology `pointTopology`.
Representations are complex smooth representations with carriers in universe
`max (u + 1) v`, the universe of `aubertReps`. For a finite set `K` of simple relative
roots, `P_K = M_K ⋉ U_K` is the standard parabolic and `M_K(k) = levi i ν K`, with the
subspace topology. For a standard cocharacter `ζ` of `K`
(`IsStandardCocharacter i ν (rootSet i ν K) ζ`), the opposite parabolic
`P̄ = M_K ⋉ Ū` is the dynamic parabolic of `ζ⁻¹` (`oppositeParabolic i ζ`,
`oppositeUnipotent i ζ`). It has the same Levi factor `levi i ν K`. The functors
`canonicalStandardInductionFunctor` and `canonicalOppositeInductionFunctor`, from the
module `RationalOppositeInduction`, are normalized induction from `P_K` and from `P̄`.
`D_G = rationalAubertFunctor hG i ν hi hν`, from the module `RationalAubertFunctor`,
depends on a linear order of the simple roots `aubertRoots hG i ν`. Every statement
below quantifies over these orders.

## Declarations

- `transportedInvolutionIso E PA PB hE D e`: category theory. Let `E : A ≌ B` be an
  equivalence whose functor sends the full subcategory `PA` into `PB`. Then an
  isomorphism `PB.ι ⋙ D ⋙ D ≅ PB.ι` gives
  `PA.ι ⋙ (E.functor ⋙ D ⋙ E.inverse) ⋙ (E.functor ⋙ D ⋙ E.inverse) ≅ PA.ι`.
- `aubertLeviScheme_isConnectedReductive`: the standard Levi scheme
  `Standard.leviScheme i ν (rootSet i ν K)` is connected reductive (from
  `BruhatTits.SpecialCompact.standardLevi_isConnectedReductive`).
- `leviAubertTorus hG i ν K`: the torus `Standard.leviTorusHom i ν (rootSet i ν K)`,
  which is `i` factored through the Levi scheme. It is maximal split
  (`leviAubertTorus_isMaximalSplitTorus`), and `ν` is generic for it
  (`leviAubertTorus_isGenericCocharacter`).
- `rationalLeviAubertFunctor hG i ν hi hν K`: the Aubert functor `D_M` of `M_K(k)`.
  It is `rationalAubertFunctor` of the Levi scheme `M_K` with torus `leviAubertTorus`
  and the same `ν`, transported to `levi i ν K` along the canonical topological group
  isomorphism `leviRationalPointHomeomorph i ν K`. Concretely it is
  `pullbackFunctor e ⋙ D ⋙ pullbackFunctor e.symm`. It takes a linear order of the
  Levi's simple roots as an instance argument.
- `rationalLeviAubertFunctor_preservesFiniteLength`: `D_M` preserves finite length.
- `canonicalStandardJacquet_preservesFiniteLength` and
  `canonicalOppositeJacquet_preservesFiniteLength`: the normalized Jacquet functors
  `r_{P_K}` and `r_{P̄}` (`jacquetFunctor` of the two decompositions) preserve finite
  length. They follow from `dynamicJacquetFiniteLength`, because `P_K` and `P̄` are
  dynamic parabolics: of a standard cocharacter, and of the inverse of `ζ`.
- `RationalAubertFunctorInvolutivityStatement`: there is a natural isomorphism
  `D_G ∘ D_G ≅ id` on the full subcategory `SmoothRep.finiteLengthProperty` of
  finite-length representations of `G(k)`.
- `RationalAubertFunctorJacquetStatement`: there is a natural isomorphism
  `r_{P_K} ∘ D_G ≅ D_M ∘ r_{P̄}` on finite-length representations of `G(k)`.
- `RationalAubertOppositeInductionStatement`: this is Theorem B.2.3(5) for the
  connected Aubert functor. There is a natural isomorphism
  `D_G ∘ i_{P_K} ≅ i_{P̄} ∘ D_M` on finite-length representations of `M_K(k)`.
- `rationalAubertOppositeInductionStatement_of_involutivity_of_jacquet`: the
  involutivity statement and the Jacquet statement together imply the
  opposite-induction statement.

## Relation to the source

- The opposite-induction statement asserts a natural isomorphism of functors on the
  finite-length subcategory, which is more than the objectwise isomorphism printed in
  (5). Naturality is the compatibility with maps of inducing representations.
- It treats the standard parabolics `P_K` of the chosen minimal parabolic, with
  standard Levi factors `M_K`, together with their opposites. Here the opposite
  parabolic is presented as the dynamic parabolic of `ζ⁻¹` for a standard cocharacter
  `ζ` of `K`. Parabolics that are not standard are not covered by this file.
- The involutivity statement is a natural form of (4). Part (4) itself is
  objectwise.
- The Jacquet statement is not part of Theorem B.2.3. Given involutivity, the Jacquet
  statement and the opposite-induction statement are equivalent by uniqueness of
  adjoints; this file proves only that the Jacquet statement implies the
  opposite-induction statement. The Jacquet statement's image in the Grothendieck group is the
  compatibility of the Aubert involution with Jacquet modules (Aubert, Théorème 1.7(2)),
  in which the longest-element conjugation is absorbed into the opposite parabolic.
  The Library states that Grothendieck-group form as
  `RationalJacquetCompatibilityStatement` (module `RationalJacquetTarget`).

## Proof of the reduction

Frobenius reciprocity, `FrobeniusAdjunction.normalizedFrobeniusAdjunction`, gives
`r_{P_K} ⊣ i_{P_K}` and `r_{P̄} ⊣ i_{P̄}`. Its unimodularity inputs are
`standardUnipotent_isUnimodular_of_standardCocharacterStatement` for `U_K` and
`DynamicNormalization.dynamicUnipotent_isUnimodular` for `Ū`.

The involutivity of `D_M` is the involutivity statement applied to
`(M_K, leviAubertTorus, ν)`. It is transported to `levi i ν K` by
`transportedInvolutionIso` along `SmoothRep.pullbackEquivalence`, whose functor
preserves finite length (`SmoothRep.pullbackFunctor_preservesFiniteLength`).

All the functors involved preserve finite length:

- induction, by `canonicalStandardInduction_preservesFiniteLength` and
  `canonicalOppositeInduction_preservesFiniteLength`;
- the Jacquet functors, by the two lemmas above;
- the Aubert functors, by `rationalAubertFunctor_preservesFiniteLength` and
  `rationalLeviAubertFunctor_preservesFiniteLength`.

On the finite-length subcategories, `D_G` and `D_M` are therefore involutions. So the
right adjoints of the two sides of `r_{P_K} ∘ D_G ≅ D_M ∘ r_{P̄}` are isomorphic. These
right adjoints are `D_G ∘ i_{P_K}` and `i_{P̄} ∘ D_M`. This step is
`Langlands.Endoscopy.CoTempered.inductionIsoOfInvolutionOn`, from the module
`Langlands.Endoscopy.CoTempered.AubertInductionAdjoint`.

The induction functors are used at carrier universe `max (u + 1) v`. Their targets
have carriers in `max u (max (u + 1) v)`, which is the same universe.

## What this file does not contain

This file does not prove the involutivity statement or the Jacquet statement, so it
does not prove the opposite-induction statement.
