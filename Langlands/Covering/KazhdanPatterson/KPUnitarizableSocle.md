# Unitarizable genuine representations from strict profile norms

This module turns an irreducible subrepresentation `V` of a uniform covered
cuspidal induction into a genuine representation `π` of the
Kazhdan–Patterson cover, and proves that `π` is irreducible, admissible and
unitarizable when the cuspidal datum has a unitary central character and the
Jacquet profiles of `V` satisfy the strict norm inequalities. This is the
unitarity step in the argument of Lapid and Mínguez, Lemma A.3, which Kaplan,
Lapid and Zou, §7.1, use for Kazhdan–Patterson covers: an irreducible
representation that satisfies Casselman's criterion is square-integrable
modulo the centre, hence unitarizable.

## Setting

Let `σ` be a cocycle of `GL_{md}` with values in the `n`-th roots of unity,
`D` local splitting data for its projection, `n` invertible in `F`, and `ε` a
faithful character of the coefficients. Let `B = BlockShape.uniform m d hd` be
the uniform shape with `m` blocks of size `d > 0`, `I` its root set and
`M̃_I = kpStandardLevi σ I`. Let `κ`, `H`, `c` and `mB` be the data of
`coveredLeviBlockScalarPower`, as in the module `KPProfileMaximalStrictSpectra`.
`kpWholeLeviEquiv σ D` is the identification of the covered standard Levi of
the full root set with the whole cover.

## Statements

- `kpWholeLeviGenuineRep σ D ε V hV`: a smooth representation `V` of the
  covered standard Levi of the full root set, on which every coefficient `b`
  acts by `ε b`, read as a genuine smooth representation of the cover. It is
  the pullback of `V` along the inverse of `kpWholeLeviEquiv σ D`.
- `kpWholeLeviGenuineRepIso`: pulling `kpWholeLeviGenuineRep σ D ε V hV` back
  along `kpWholeLeviEquiv σ D` gives a representation isomorphic to `V`.
- `HasKPUniformProfile.of_iso`: a Jacquet profile `HasKPUniformProfile A X e`
  transfers along an isomorphism `X ≅ Y`.
- `exists_isUnitarizable_of_profileNorms`: assume `m > 0` and:
  - `τ` is an irreducible, quasicuspidal, genuine representation of the
    uniform covered Levi;
  - `coveredLeviBlockScalarPower B σ κ H c mB n i ϖ` acts on `τ` by a scalar
    `zf i` for every block `i`;
  - the pullback `A` of `τ` along `kpShapeLeviEquiv` to `M̃_I` has central
    character `χ`, and `χ` is regular (`IsKPUniformRegularCharacter`);
  - every element `z` of the centre of the cover acts on `τ` by `ω z`, where
    `ω` is a unitary character (`‖ω z‖ = 1`);
  - `V` is an irreducible smooth representation of the covered standard Levi
    of the full root set, with an injective morphism `ι` into the Levi
    induction of `A`;
  - for all `0 < j < m` and every block permutation `e` with
    `HasKPUniformProfile A V e`, the product of `‖zf (e p)‖` over the first
    `j` blocks `p` is less than `1`.

  Then there is a genuine representation `π` of the cover that is
  irreducible, admissible and unitarizable, and whose pullback along
  `kpWholeLeviEquiv σ D` is isomorphic to `V`.

The hypothesis `m > 0` gives `md > 0`, which the covered Casselman test
requires.

## Proof

Let `P` be the normalized induction of `τ`.
`kpNormalizedInductionShapeIso` identifies the pullback of `P` along
`kpWholeLeviEquiv` with the Levi induction of `A`. Through this isomorphism and
the injective `ι`, every element of the cover that acts on `P` by a scalar acts
on `V` by the same scalar. The coefficients act on `P` through `ε`, since `P`
is genuine. So `V` satisfies the hypothesis of `kpWholeLeviGenuineRep`. Let
`π` be the resulting genuine representation. `P` has central character `ω` by
`kpNormalizedInduction_hasCentralCharacter`, so the centre acts on `π` through
`ω`.

- Irreducibility: pullback along a continuous group isomorphism preserves
  irreducibility (`smoothPullback_isIrreducible_iff`).
- Admissibility: irreducible smooth representations of the covered standard
  Levi are admissible (`kpStandardLevi_isAdmissible_of_isIrreducible`, applied
  to the full root set with the covered cuspidal theory `kpLeviCuspidalTheory`),
  and admissibility is preserved by pullback
  (`isAdmissible_comp_continuousMulEquiv`).
- Unitary central character: `Renard.CompactRepresentation.nonempty_unitaryCentralCharacter`
  turns the central action through the unitary `ω` into a
  `UnitaryCentralCharacter` of `π`.
- Subquotient: `π` is a subrepresentation of `P`, by the pullback of `ι`
  composed with the isomorphism above, so it is a subquotient.
- Strict spectra: the pullback of `π` embeds into the Levi induction of `A`
  through `V`. Jacquet profiles transfer along the isomorphism with `V`
  (`HasKPUniformProfile.of_iso`). So `hasStrictKPMaximalJacquetSpectra_of_profileNorms`
  (module `KPProfileMaximalStrictSpectra`) gives
  `HasStrictKPMaximalJacquetSpectra` for `π`.
- Unitarizability: `kpIsUnitarizable_of_strictMaximalJacquetSpectra` (module
  `KPCasselmanUnitarity`), applied with `kpCasselmanSufficiency` and a Haar
  measure on the quotient of the cover by its centre with the Borel structure.

## References

- Kaplan, Lapid, Zou, *Classification of irreducible representations of
  metaplectic covers of GL(r)*, Represent. Theory 27 (2023), 1041–1087, §7.1
  after Proposition 7.2 (printed p. 1082).
- Lapid, Mínguez, *On parabolic induction on inner forms of the general linear
  group over a non-archimedean local field*, Selecta Math. (N.S.) 22 (2016),
  2347–2400 (manuscript arXiv:1411.6310v3), Appendix A (by Lapid, Mínguez and
  Tadić), Lemma A.3.
- Ban, Jantzen, *The Langlands quotient theorem for finite central extensions
  of p-adic groups*, Glas. Mat. Ser. III 48(68) (2013), 313–334, §3.2 and
  Theorem 3.4 (printed pp. 326–327): Casselman's square-integrability
  criterion for finite central extensions, as formulated in
  `KPCasselmanSufficiencyStatement`.
