# The standard Levi complement statement for type E₆

This module proves `TypeE6StandardLeviComplementStatement.{u}`, stated in
[`Rational.NumberFieldTypeE6QuadraticCentralProductReduction`](NumberFieldTypeE6QuadraticCentralProductReduction.md),
in every universe `u`. The mathematics is the construction in Platonov and Rapinchuk,
*Algebraic Groups and Number Theory* (1994), §6.8, printed pp. 383–384. There `G` is simply
connected of type E₆ and `C` is the centralizer of a cocharacter singling out `α₂` and `α₄`.
Then `H = [C, C]` is simply connected of type `A₂ × A₂`, and `B = Z_G(H)` (read as its identity
component) is simply connected of type `A₂`. The two groups commute and `C ⊆ HB`.

## Statements

- `commute_of_baseChange`: let `b : S' ⟶ S` be flat and surjective, and let `h : H ⟶ G` and
  `a : A ⟶ G` be homomorphisms of group schemes over `S`. If the images of the points of the
  base changes of `H` and `A` along `b` commute in the base change of `G`, over every test
  scheme over `S'`, then the images of the points of `H` and `A` commute in `G`, over every test
  scheme over `S`.
- `TitsIndexData.exists_standardLeviComplement_typeE6`: the conclusion of the statement under
  its hypotheses on `ν` alone. Let `F` be a field of characteristic zero, `K` a field over `F`,
  and `G` an affine simply connected group over `F`, locally of finite type. Let
  `d : TitsIndexData G_K` have Cartan matrix `CartanMatrix.E 6` in a numbering `e`. Let
  `c₁ : C₁ ⟶ G` be a closed connected reductive subgroup whose base change to `K` represents
  the dynamic centralizer of a cocharacter `ν` of `d.splitTorus`. Suppose `ν` pairs to `m > 0`
  with the restrictions of the simple roots numbered `1` and `3` and to `0` with the others.
  Then there are closed simply connected subgroups `h : H ⟶ G` and `a : A ⟶ G` such that:
  - the images of their points commute over every test scheme;
  - `c₁` factors through every closed subgroup through which `h` and `a` factor;
  - both have a Tits index of type `A₂` power (`TitsIndexData.IsTypeA2Power`).
- `typeE6StandardLeviComplement : TypeE6StandardLeviComplementStatement.{u}`.

The statement's hypotheses `FiniteDimensional F K` and `IsGalois F K` are not used, nor are
the cocharacters `ν₁` and `ν₃` with their pairing hypotheses.

## The two subgroups

- `H` is the derived subgroup `d₀ : D ⟶ C₁` of `C₁` (`derivedSubgroupRepresentability`), with
  `h = d₀ ≫ c₁`. It is semisimple (`derivedSubgroupSemisimple`).
- Choose a maximal torus `t : T ⟶ D` (`maximalTorusExistence`). Let `c : C ⟶ G` be the
  centralizer in `G` of its image (`fieldCentralizerRepresentability`). Then `A` is the derived
  subgroup `l : A ⟶ C` of `C`, with `a = l ≫ c`.

## Passing to the separable closure

Let `E` be the separable closure of `K`. It is algebraically closed, since it has
characteristic zero and so is perfect. Both `F → K` and `K → E` are flat and surjective
(`fieldExtension_fpqc`). Write `p` for the split pinning of the Tits index `d`, over `E`. The
base change of `c₁` to `E` represents the dynamic centralizer of `ν` mapped into the pinned
torus of `p` (`d.absoluteCocharacter ν`), and this cocharacter pairs to `m` with the simple roots `1` and `3` and to `0` with the others.
The base changes of `d₀` and `l` to `E` are derived subgroups
(`derivedSubgroup_baseChange_eq_of_field`). Then:

- `SplitPinning.standardLeviDerivedPinning_with_face` gives a split pinning `R` of `D_E` on the
  zero face of `ν`, and shows that `D_E` is simply connected. By
  `isSimplyConnected_fieldExtension_iff`, applied twice, `D` is simply connected.
- The base change of `T` is a maximal torus of `D_E` (`maximalTorusBaseChange`). It is
  conjugate to the pinned torus of `R` by a point `x` of `D_E`
  (`maximalTorusSeparableConjugacy`). Let `x_G` be the image of `x` in `G_E`. Then the base
  change of `c`, followed by conjugation by `x_G`, represents the centralizer of the pinned
  torus of `R` (`torusCentralizer_baseChange` and
  `SubgroupFunctor.IsRepresentedBy.torusCentralizer_of_iso_square`).
- With this conjugated `c`, `SplitPinning.exists_complementaryLeviPinning` gives a split pinning
  `Q` of `A_E` of type `A₂` (a `TypeE6ComplementaryLeviPinning`) and shows that `A_E` is simply
  connected; hence `A` is simply connected.

## Commutation

Over `E`, `SplitPinning.commute_derivedLevi_complementaryLevi`
([`Rational.TypeE6ComplementaryLeviCommutation`](TypeE6ComplementaryLeviCommutation.md)) shows
that points of `D_E`, moved by conjugation by `x`, commute with points of `A_E` in `G_E`, where
`A_E` maps to `G_E` by the conjugated `c`. Conjugation by `x` on `D_E` matches conjugation by
`x_G` on `G_E` (`innerIso_hom_comp`). So both images are conjugated by `x_G`
(`comp_innerIso_hom`), and `Commute.conj_iff` removes the conjugation. This gives commutation of
the base changes of `h` and `a` to `E`. `commute_of_baseChange` descends it to `K` and then to
`F`.

`commute_of_baseChange` itself is proved as follows. Pull a test scheme `T` back along `b`. The
projection `q` from the pullback to `T` is an epimorphism of schemes
(`Flat.epi_of_flat_of_surjective`). The points `q ≫ x` and `q ≫ y` correspond to points of the
base changes (`baseChangePointsEquiv`). This correspondence respects the group laws, so the two
products agree after composing with `q`, and cancelling `q` proves the claim.

## Containment

Let `i : D' ⟶ G` be a closed subgroup through which `h` and `a` factor. Over `E`:

- the base change of `h` factors through the base change of `i`;
- the base change of `a`, followed by conjugation by `x_G`, factors through the base change of
  `i`, via conjugation by the image of `x` in `D'_E` (`innerIso_hom_comp`).

`SplitPinning.range_le_of_derivedLevi_complementaryLevi` (in the same module) then shows that
the image of the base change of `c₁` lies in the image of the base change of `i`. Images commute
with base change (`SubgroupFunctor.range_baseChangeHom`), and containment in the image of a
closed subgroup descends along flat surjective field extensions
(`SubgroupFunctor.baseChange_le_range_iff`). Applied twice, this shows that the image of `c₁`
lies in the image of `i` over `F`. The factorization is
`SubgroupFunctor.IsRepresentedBy.liftOfLE`.

## Tits indices

Both `D` and `A` are semisimple, so they have Tits indices over `F` and over `K`
(`titsIndexExistence`). Their Cartan matrices are compared through two bijections of simple
vertices:

- `TitsIndexData.exists_cartan_equiv_of_fieldExtension`, from the Tits index over `F` to the one
  over `K`;
- `TitsIndexData.exists_cartan_equiv_of_splitPinning`
  ([`Rational.TitsIndexSplitPinningCartan`](TitsIndexSplitPinningCartan.md)), from the Tits index
  over `K` to the split pinnings `R` and `Q` over `E`.

- For `D`: the simple roots of `R` are the simple roots of `p` on which `ν` vanishes
  (`R.vertices`), with Cartan matrix that of `p` (`R.cartan_eq`). These are the vertices
  numbered `0, 2, 4, 5`, outside `shortArmAndCenter`. Number them as the two chains `0 — 2` and
  `4 — 5` by `Fin 2 × Fin 2`. The restriction of `CartanMatrix.E 6` to them is checked by
  `decide` to be `CartanMatrix.A 2` within each chain and `0` across. So the Tits index of `D`
  has type `A₂` power with `J = ULift (Fin 2)`.
- For `A`: `Q.numbering` and `Q.cartan_eq` give type `A₂` power with `J = PUnit`.
