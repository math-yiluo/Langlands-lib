# Induction from the opposite parabolic commutes with the contragredient

Module: `Langlands.Representation.Aubert.General.RationalOppositeInductionDuality`.

## Mathematical content

Let `G` be a connected reductive group over a nonarchimedean local field `k`, with
maximal split torus `T`, generic cocharacter `ν`, and standard parabolic
`P_K = M_K ⋉ U_K` attached to a finite set `K` of simple roots. A standard cocharacter
`ζ` of `K` determines the opposite parabolic `P̄ = M_K ⋉ Ū`, where `Ū` is the
unipotent radical opposite to `U_K`. Write `i_{P̄}` for normalized smooth induction from
`P̄` (`canonicalOppositeInductionFunctor`).

The theorem says that `i_{P̄}` commutes with the smooth contragredient, naturally in
admissible inducing representations: for admissible `σ` there is an isomorphism
`(i_{P̄} σ)∨ ≅ i_{P̄}(σ∨)`, and these isomorphisms are natural in `σ`. This is the
duality of normalized parabolic induction of Casselman, *Introduction to admissible
representations of p-adic groups*, Chapter III, Proposition III.1.1 (source
`casselman-2019-jacquet-module`), for an arbitrary parabolic, applied here to `P̄`. The
Library holds the same statement for standard parabolics as
`rationalNaturalInductionDuality` (module `RationalInductionDualityProof`).

## Declarations

- `IsSemidirectDecomposition.continuous_projection_of_levi_eq h h' e hc`: for two
  semidirect decompositions `P = M ⋉ U` and `P = M' ⋉ U` of the same subgroups with
  `M' = M`, continuity of the projection of the first gives continuity of the projection
  of the second.
- `RationalPointFamily.canonicalOppositeInductionDuality hG i ν hi hν`: for every
  `K`, every standard cocharacter `ζ` of `K` and `hζ`, there is a family `E A hA`
  of isomorphisms
  `(i_{P̄} A).contragredient ≅ i_{P̄} (A.contragredient)` indexed by admissible
  representations `A` of `M_K(k)` (`SmoothRep.{0, u, w} ℂ (levi i ν K)`), such that
  `contragredientHom (i_{P̄}.map f) ≫ (E A hA).hom = (E B hB).hom ≫
  i_{P̄}.map (contragredientHom f)` for every morphism `f : A ⟶ B` of admissible
  representations. Its signature has the same shape as
  `canonicalOppositeJacquet_preservesFiniteLength`: `K`, `ζ` and `hζ` are quantified
  in the statement after the instances on `G(k)`.
- `RationalPointFamily.canonicalOppositeInductionDualityIso hG i ν hi hν K ζ hζ A hA`:
  the isomorphism `(i_{P̄} A).contragredient ≅ i_{P̄} (A.contragredient)` for an
  admissible `A`, chosen from `canonicalOppositeInductionDuality` (the family `E`).
- `RationalPointFamily.canonicalOppositeInductionDualityIso_natural hG i ν hi hν`: the
  naturality square above for `canonicalOppositeInductionDualityIso`, for every morphism
  `f : A ⟶ B` of admissible representations.

## Proof

The proof applies the generic duality theorem `exists_natural_of_compactSpace` to the
semidirect decomposition `P̄ = M_K ⋉ Ū` (`opposite_isSemidirectDecomposition`). Its
hypotheses are checked as follows.

- `P̄` is the dynamic parabolic of the inverse `χ` of `ζ`, so it is closed
  (`isClosed_dynamic_parabolic`) and `P̄ \ G(k)` is compact
  (`BruhatTits.dynamicParabolicQuotientCompact`). `Ū` is closed
  (`isClosed_oppositeUnipotent_localField`).
- `M_K` equals the dynamic centralizer of `χ`: this is the Levi part of the standard
  cocharacter property of `ζ` combined with `Dynamic.centralizer_inverseCocharacter`.
  The projection of the dynamic decomposition is continuous
  (`continuous_dynamic_projection`), so `continuous_projection_of_levi_eq` makes the
  projection `P̄ → M_K` continuous. Then `M_K(k)` is closed in `P̄`, and `P̄`, `Ū` and
  `M_K(k)` are locally compact.
- `G(k)` is unimodular (`rationalReductiveUnimodularity`), and so is `M_K(k)`
  (`standardLevi_modularCharacter_eq_one`). The Haar modulus of conjugation on `Ū` is
  unimodular (`DynamicNormalization.dynamicUnipotent_isUnimodular`). Then
  `IsSemidirectDecomposition.modularCharacter_eq_restrictCharacter_of_unimodular` shows
  that the modular character of `P̄` is the restricted Haar modulus of conjugation on
  `Ū`.

## Relation to the source

The theorem is one of the inputs to AGIKMS (Atobe, Gan, Ichino, Kaletha, Mínguez, Shin,
*Local intertwining relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3), Appendix B, Theorem B.2.3(5), p. 159. There the Aubert dual of
`i_P σ` is compared with induction from the opposite parabolic `P̄`. The paper uses
this duality of induction without stating it separately.
