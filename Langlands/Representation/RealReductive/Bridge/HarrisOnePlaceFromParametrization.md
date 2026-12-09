# The one-place Harris classification from the discrete-series parametrization

Module `Langlands.Representation.RealReductive.Bridge.HarrisOnePlaceFromParametrization`,
namespace `Langlands.RealReductive`.

## Statement

`HarrisOnePlaceFromParametrizationStatement` (universes `a h`) is the implication

```
(∀ n : ℕ, 0 < n → DiscreteSeriesParametrizationStatement.{0, 0, h} (clozelNoncompactUnitary n)) →
  HarrisOnePlaceDiscreteSeriesStatement.{a, h}
```

and the theorem `harrisOnePlaceFromParametrization` proves it.

- The premise is the Library's discrete-series parametrization
  `DiscreteSeriesParametrizationStatement` (module
  `Langlands.Representation.RealReductive.DiscreteSeriesParametrizationStatement`), for the real
  reductive groups `clozelNoncompactUnitary n` of `U(n - 1, 1)`, `0 < n`. It is the
  shifted-lattice formulation for a connected reductive `⁰G`: every irreducible discrete series
  has a regular Harish-Chandra parameter `λ` on a compact Cartan subalgebra `𝔱`, with `λ - ρ_λ`
  integral; every such parameter occurs; two discrete series are equivalent exactly when their
  parameters are conjugate under the compact Weyl group; the parameter `λ` fixes the
  infinitesimal character of a Harish-Chandra module; and the centre of `⁰G` lies in the compact
  Cartan subgroup and acts through a character with differential `λ - ρ_λ`. Harish-Chandra's
  original classification (Harish-Chandra 1966, Theorem 16, p. 96) parametrizes the discrete
  series by regular elements of the character lattice of the compact Cartan subgroup, for
  connected semisimple groups under the acceptability assumption of §39, p. 90. The page
  `DiscreteSeriesParametrizationStatement.md` explains how the shifted-lattice form for connected
  reductive groups, including the action of the centre, follows from it by a finite central
  cover and descent.
- The conclusion is `HarrisOnePlaceDiscreteSeriesStatement` (module
  `Langlands.Shimura.PEL.HarrisOnePlaceDiscreteSeriesStatement`). There is one place and the
  group is `HarrisUnitaryGroup n Unit ()` of signature `(n - 1, 1)`. Fix a Haar measure `μ`, a
  central character `η`, a nonzero Lie module `ξ` and an antitone weight `wt`. Suppose that
  `t • 1` acts through `η` by `t ^ ∑ wt`, and that `Z(𝔤𝔩_n(ℂ))` acts on `ξ` (through
  `harrisMatrixPlaceLie n Unit ()`) by the lower Verma character of `wt ∘ rev`. Then the bounded
  equivalence classes of matrix packet members, `HarrisMatrixPacketClasses n Unit () μ η ξ`, are
  in bijection with `HarrisWeylQuotient () hn`. Kottwitz defines the discrete-series packet
  `Π∞⁰` of the similitude group `G(ℝ)` by the central and infinitesimal characters of the
  contragredient coefficient (Kottwitz 1992, §1, p. 657), and sums over it by cosets of the real
  Weyl group in the complex Weyl group (§3, proof of Lemma 3.1, p. 659). The bijection here is
  the corresponding one-place statement for the norm-one group, and this module proves it from
  the premise.

The two statements describe the same group in two ways. The modules
`Langlands.Representation.RealReductive.Bridge.HarrisClozelZeroGroup` and
`Langlands.Representation.RealReductive.Bridge.HarrisClozelRepresentation` relate them. They
identify the groups, compact subgroups and Lie algebras. They pass representations both ways
(`harrisClozelRepresentation`, `harrisClozelMatrixRepresentation`). They compare the Lie action
of a matrix realization with a Harish-Chandra module (`harrisClozelLie`, `harrisClozelLie_eq`).
On `𝔱 = clozelCartan n`, the packet parameters `IsPacketParameter wt` are the forms
`cartanForm ((wt + ρ_std) ∘ π)` for permutations `π`. Their Weyl classes are in bijection with
`HarrisWeylQuotient () hn` (`packetParameterClassesEquiv`, module
`Langlands.Representation.RealReductive.Instances.ClozelNoncompactUnitaryPacketParameters`).

## Auxiliary results

- `isWeylConjugate_clozelCartan_equivalence hn`: Weyl conjugacy of forms on `clozelCartan n` is
  an equivalence relation. By `isWeylConjugate_cartanForm_iff`, it is equality after a
  permutation that maps the first `n - 1` coordinates among themselves.
- `exists_circle_eq_smul_one_of_mem_center hn z`: a central element of
  `HarrisUnitaryGroup n Unit ()` is a scalar matrix `t • 1` with `t` on the unit circle
  (from `exists_harrisSignatureCircleScalar_eq_of_mem_center`).
- `clozelNoncompactUnitaryZeroGroupEquiv_mem_center z`: the isomorphism with `⁰G` maps the centre
  into the centre.
- `harrisMatrixPlaceLie_unit_bijective`: with one place, `harrisMatrixPlaceLie n Unit ()` is
  bijective. It reindexes the single matrix factor by `Fin.revPerm`.
- `lift_comp_eq_lift_map π f x`: lifting `π ∘ f` to the enveloping algebra is lifting `π` after
  `LieEnvelopingEquiv.map f`.
- `exists_map_harrisMatrixPlaceLie_eq Z`: every central element `Z` of the enveloping algebra of
  `HarrisUnitaryLieAlgebra n Unit` is the image of a central element of `U(𝔤𝔩_n(ℂ))` under
  `harrisMatrixPlaceLie n Unit ()`.
- `Langlands.Shimura.KottwitzReal.eq_of_smul_one_eq_smul_one`: on a nonzero space, `c • 1 = d • 1` forces `c = d`.
- `nontrivial_harishChandraSpace δ hirr hunit`: the Harish-Chandra space of an irreducible
  unitary `δ` is nonzero. The proof: `δ` is admissible
  (`isAdmissible_of_isIrreducible_isUnitary`), so its Harish-Chandra space is the space of
  `K`-finite vectors (`harishChandraSpace_eq_kFiniteVectors`). That space is dense
  (`topologicalClosure_inf_kFiniteVectors`), and the Hilbert space is nonzero.
- `hasCommonInfinitesimalCharacter_of_harrisMatrixPlace` and
  `eq_of_hasCommonInfinitesimalCharacter`: suppose `Z(𝔤𝔩_n(ℂ))` acts by scalars on two Lie
  modules of the Harris Lie algebra through the matrix place. If the scalars agree, the modules
  have a common infinitesimal character. Conversely, on nonzero modules with a common
  infinitesimal character the scalars agree (`hasCommonInfinitesimalCharacter_harrisMatrixPlace`).

## The infinitesimal character

`hasCommonInfinitesimalCharacter_harrisClozelLie_iff` takes:

- an irreducible unitary `δ`;
- a Lie action `dπ` on its Harish-Chandra space on which each central `z` of the enveloping
  algebra acts by `χ z`, where `χ` is the infinitesimal character of a regular parameter `lam`
  (`IsInfinitesimalCharacterOfParameter`);
- a nonzero `ξ` as in `HarrisOnePlaceDiscreteSeriesStatement`.

It proves: `ξ` and `harrisClozelLie hirr hunit dπ` have a common infinitesimal character if and
only if `IsPacketParameter wt lam`.

Proof:

1. `harrisClozelLie hirr hunit dπ` is `dπ ∘ harrisClozelLieEquiv n`, conjugated by the linear
   equivalence `harrisClozelFiniteEquiv`. `commonCharacter_conj_iff` removes the conjugation.
2. `lift_harrisMatrixPlaceLie_center` shows that `z ∈ Z(𝔤𝔩_n(ℂ))` acts on the Harish-Chandra
   space through the matrix place by `χ (clozelCenterEquiv z)`.
3. Both spaces are nonzero. By the two auxiliary results, a common infinitesimal character is
   the same as `χ (clozelCenterEquiv z)` being the lower Verma character of `wt ∘ rev` at every
   `z`.
4. By `infinitesimalCharacter_eq_weight_iff_of_isRegular`, the last condition is
   `IsPacketParameter wt lam`.

`isPacketParameter_of_isHarrisMatrixPacketMember` applies this to a packet member `T`, with
`δ = harrisClozelRepresentation T`. There `harrisClozelLie_eq` identifies `harrisClozelLie` with
`T.lie`, since `T.lie` differentiates the action (`T.differentiates`).

## The central character

`harrisClozelAction_center_of_isPacketParameter` takes a packet parameter `lam` and a
representation `δ` of `⁰G` on which each central `z` acts by `ξc z`. Here `ξc` is a character of
the compact Cartan subgroup with differential `lam - ρ_lam`. It proves: if `η` satisfies the
central hypothesis of `HarrisOnePlaceDiscreteSeriesStatement`, the transferred action
`harrisClozelAction δ` has central character `η`. A central element is `t • 1`
(`exists_circle_eq_smul_one_of_mem_center`). `IsPacketParameter.character_of_scalar` gives
`ξc (t • 1) = t ^ ∑ wt`, and that is `η` at the element.

## Proof of the classification

Fix the data of `HarrisOnePlaceDiscreteSeriesStatement` and apply the premise to `n`, the
connected group `⁰G` (`connectedSpace_clozelNoncompactUnitary_zeroGroup`), the image Haar
measure `μ.map (harrisClozelZeroEquiv n)` and the compact Cartan subalgebra `clozelCartan n`
(`isCompactCartan_clozelCartan`).

1. **The parameter of a member.** Let `T` be a packet member. `harrisClozelRepresentation T` is
   irreducible (`harrisClozelRepresentation_isIrreducible`). It is a discrete series
   (`isDiscreteSeries_clozelNoncompactZero_iff`). The premise gives it a regular parameter
   `lam_T` and a Harish-Chandra module with the infinitesimal character of `lam_T`. By
   `isPacketParameter_of_isHarrisMatrixPacketMember`, `lam_T` is a packet parameter. A choice of
   `lam_T` for each member defines the map `Φ` from `HarrisMatrixPacketClasses n Unit () μ η ξ`
   to the Weyl classes of packet parameters. `Φ` is well defined: equivalent members give
   equivalent representations (`harrisClozelRepresentation_isEquivalent_iff`), so the premise
   makes their parameters Weyl conjugate.
2. **Injectivity.** Suppose that the images under `Φ` of the classes of two members are equal.
   Then their parameters are Weyl conjugate (`Quot.eqvGen_exact` and `isWeylConjugate_clozelCartan_equivalence`). The premise
   makes their representations equivalent, and so the members are equivalent.
3. **Surjectivity.** The premise gives a discrete series `δ` with parameter `lam`, for a packet
   parameter `lam`. It also gives a Harish-Chandra module `(ρ, dπ)` with the infinitesimal
   character of `lam`, and the central character `ξc`. `T = harrisClozelMatrixRepresentation
   hirr hunit hHC` is a packet member:
   - it is a discrete series, by `isDiscreteSeries_clozelNoncompactZero_iff`;
   - its central character is `η`, by `harrisClozelAction_center_of_isPacketParameter`;
   - it has the infinitesimal character of `ξ`, by
     `hasCommonInfinitesimalCharacter_harrisClozelLie_iff`.

   Its representation is equivalent to `δ`
   (`harrisClozelRepresentation_harrisClozelMatrixRepresentation_isEquivalent`). So `lam_T` and
   `lam` are Weyl conjugate, and `Φ` maps the class of `T` to the class of `lam`.

Composing the bijection `Φ` with `packetParameterClassesEquiv hn hwt` gives the required
equivalence with `HarrisWeylQuotient () hn`.

The theorem uses only the axioms `propext`, `Classical.choice` and `Quot.sound`. Its proof sets
`maxHeartbeats` to `400000`.

## Sources

- Harish-Chandra, *Discrete series for semisimple Lie groups II*, Acta Math. 116 (1966),
  §39, p. 90 (the acceptability assumption) and Theorem 16, p. 96: the original classification
  by the regular character lattice, of which the premise is the Library's shifted-lattice
  formulation for connected reductive groups.
- R. E. Kottwitz, *On the λ-adic representations associated to some simple Shimura varieties*,
  Invent. Math. 108 (1992), §1, p. 657: the discrete-series packet of the similitude group at
  the real place, given by the central and infinitesimal characters of the contragredient
  coefficient; §3, proof of Lemma 3.1, p. 659: the sum over that packet by Weyl cosets.

The deduction itself does not follow a source. It is derived inside the Library from the results
named above.
