# Reduction of the actual heights on the preimage of a face Levi subgroup

This module proves `leviCoverHeightReduction`, a proof of
`LeviCoverHeightReductionStatement` (in
`Langlands.Endoscopy.Weighted.LeviCoverHeightInputs`): the inputs
`LeviCoverPositionStatement` and `LeviCoverCharacterStatement` give, for every
face Levi subgroup \(L_Q\) with actual heights `FL`, its preimage \(L_{sc}\) in
\(D_{SC}\) and the unit `Us` of \(L_{sc}\) with \(K_{L_{sc}}\) the preimage of
\(K_{SC}\), the `LeviCoverHeights FC FL.levi Us` of
`LeviCoverHeightStatement` (in `Langlands.Endoscopy.Weighted.CentralizerCover`).
The source is Waldspurger, *À propos du lemme fondamental pondéré tordu*, Math.
Ann. 343 (2009), §4.4, pp. 146–147, where the heights on \(L_{sc}\) are used
without construction; the construction below is the Library's.

Throughout, `R = leviRoots A.R Q` are the roots of \(L_Q\) in `A.E`,
`a = A.Rr.subtorusSpace A.V.f` is \(\mathfrak a_R\), `HL = FL.levi` are the
heights on \(L_Q\) with Levi component \(R\), and
`res = characterRestrict Cv.πR` restricts characters of \(R\) to \(R_{sc}\).

## The space of \(L_{sc}\) (section `Space`)

For a finite set `R`, a subspace `a` and a subspace `W` of `E`:

- `space R W = (centralSpace R)ᗮ ⊔ W`; `roots R W` are the elements of `R`
  seen in it (every root lies in `(centralSpace R)ᗮ`, `mem_orthogonal_centralSpace`),
  and `levi R a W = a.comap (space R W).subtype`.
- `isLeviCoverComparison`: the inclusion `(space R W).subtypeₗᵢ` is a Levi
  cover comparison `IsLeviCoverComparison` from `roots R W`, `levi R a W` to
  `R`, `a`: its range contains `(centralSpace R)ᗮ`, it carries the roots onto
  `R` (`image_roots`), and `levi` is the preimage of `a` by definition.
- `toRoots` maps a subset of the roots of `space R W` to a subset of `E`;
  `toRoots_posSet` says it carries the positive roots of a point to those of
  its image.
- `isRegular_coe`: if `centralSpace R ≤ a`, a point regular for
  `roots R W` in `levi R a W` is regular for `R` in `a`. The roots whose
  restriction to `levi R a W` vanishes are orthogonal to `levi R a W`
  (`inner_eq_zero_of_restrictedRoot`) and then to `a`: a vector of `a` is the
  sum of its orthogonal projection on `(centralSpace R)ᗮ`, which lies in `a`
  and in `space R W`, and of a vector of `centralSpace R`, orthogonal to the
  roots.
- `mem_parabolics_of_isRegular` and `toRoots_mem_parabolics`: under the same
  hypothesis, each chamber of `roots R W` in `levi R a W` is carried by
  `toRoots` to a chamber `posSet R x` of `R` in `a`, with `x` regular.

## Characters of \(R_{sc}\) (sections `Extension` and `Characters`)

- `exists_comp_eq`: if every element of `Xc` has a positive multiple in the
  image of an additive map `res : Yc → Xc`, then every real-valued additive map
  on `Yc` vanishing on the kernel of `res` is `h ∘ res` for an additive
  `h : Xc → ℝ` (define \(h(\chi)=g(\chi')/n\) for \(\operatorname{res}\chi'=n\chi\)
  and check independence of the choice).
- `coverProject h = HL.project (h ∘ res)` is a linear map from
  \(\operatorname{Hom}(X^*(R_{sc}),\mathbb R)\) to `E`, with values in `a`.
  `coverProject_injective`: with the identity twist of `HL` and part (a) of
  the character statement, `HL.evaluate` shows that `h ∘ res = 0` forces
  `h = 0`.
- `le_range_coverProject`: with additivity of the pairing of `HL` (`hadd`)
  and the vanishing of the pairing of characters of \(R\) trivial on
  \(R_{sc}\) on `a ⊓ (centralSpace R)ᗮ` (`hkill`), every point of
  `a ⊓ (centralSpace R)ᗮ` is in the range of `coverProject` (by
  `exists_comp_eq` and `HL.separates`).
- For `W` the range of `coverProject`, `scProject` is `coverProject` with values in
  `levi R a W`, and `scProject_bijective` proves it bijective: injective by
  `coverProject_injective`, surjective because `W ≤ a` gives
  `a ⊓ space R W = (a ⊓ (centralSpace R)ᗮ) ⊔ W ≤ W`.
- `scPair` is the pairing of characters of \(R_{sc}\) with `levi R a W`,
  `x ↦ (scProject⁻¹ x)(χ)`; `scPair_scProject` and `scPair_separates` are the
  fields `evaluate` and `separates` of heights data.

## The inputs of `hadd` and `hkill` (sections `Density`, `Realization`, `Weyl`)

- `exists_lattice_posSet_eq`: if `a` is the real span of the values of an
  additive map `w : Λ → E`, every regular point `h` of `a` for a finite set `R`
  has a lattice point `w ν` that is regular with the same positive roots. The
  proof writes `h` as a finite combination \(\sum_k c_k\,w(\lambda_k)\); the
  signs of the inner products with the roots are open conditions in the
  coefficients, so they persist for the coefficients \(\lfloor Dc_k\rfloor/D\)
  with \(D\) a large integer; multiplying by \(D\) gives
  \(\nu=\sum_k\lfloor Dc_k\rfloor\lambda_k\), and
  `isRegular_and_posSet_eq_of_sign` concludes.
- `subtorusVector A.Rr A.V.f` sends a cocharacter \(\nu'\) of \(A_R\) to
  `A.Rr.vector (ν' ≫ A.V.f)`; its values span `a` (`subtorusSpace_eq`), and
  `linearMap_ext_subtorus` says that two linear forms on `a` agreeing on them
  agree.
- `exists_addMonoidHom_of_realizesPairing`: if `pair` is realized by
  `A.V` (`RootRealization.RealizesPairing`), then `ψ ↦ pair ψ x` is the
  restriction of an additive map on all characters of \(R\) (built from
  `restrictHom`, restriction of characters to \(A_R\)). This is `hadd`.
- `pair_eq_zero_of_restrict`: if a positive multiple of a character
  \(\psi\) of \(R\) is the restriction of a character \(\varphi\) of \(D\), then
  `pair ψ x = 0` for `x ∈ a ⊓ (centralSpace R')ᗮ`, where `R'` = `A.R`. The vector
  `charVector` of the restriction of \(\varphi\) to the torus of the root
  realization `A.Rr` represents its pairing; it is orthogonal to every realized root, because
  \(\varphi\) is invariant under the normalizer of the torus and the inner
  product realizes the reflections (`inner_root_charVector`); hence it lies in
  `centralSpace A.R`. With part (b) of the character statement and
  `centralSpace A.R ≤ centralSpace (leviRoots A.R Q)`, this is `hkill`.

## Assembly (`leviCoverHeightReduction`)

Given the data of `LeviCoverHeightStatement` and the two inputs:

- the heights `sc` on \(L_{sc}\) have the integral model `ML` of part 1 of the
  position statement (its points are `Us.K` by the hypothesis on `Us`), the
  model `MR` of \(R_{sc}\) of part 2, the embedding `FC.rS` (injective since
  `FC.rS ≫ FC.incl = Cv.iR` and `Cv.iR` is a monomorphism), the identity
  automorphism, roots `roots R W`, Levi space `levi R a W`, and `project`,
  `pair`, `separates`, `evaluate` from `scProject`, `scPair`;
- the unipotent subgroup of a chamber `S` is the preimage under `FC.π` of the
  unipotent subgroup of `HL` at the chamber `toRoots S`. Then `normalizes`
  and `integral` follow from those of `HL`, through `π ∘ rS = embedM ∘ πR`
  (`hrS`), the image of `Us.K` in `UL.K` (`hlevel`) and the integral points of
  `MR` (`hintR`);
- `factor`: for a chamber `S`, `toRoots_mem_parabolics` gives a regular `x`
  with `toRoots S = posSet R x`; `exists_lattice_posSet_eq` gives a
  cocharacter \(\nu'\) of \(A_R\) with the same chamber; part 3 of the position
  statement factors `g = u · rS(r) · k`, and the field `unipotent` of the
  actual heights `FL` identifies the unipotent subgroup of `HL` at
  `posSet R (vector ν')` with the unipotent radical of \(\nu'\) in \(L_Q\);
- the matched data `LeviCoverHeightData` use the isometry
  `(space R W).subtypeₗᵢ` with `isLeviCoverComparison`, `π = FC.π`,
  `πM = Cv.πR`, the fields `level` (`hlevel`), `embed` (`hrS`), `unipotent`
  (definition of the unipotent subgroups and `toRoots_posSet`) and `project`
  (by definition of `scProject`); they are actual by construction.

Helper lemmas in section `Groups`: `map_comp_apply` (rational points of a
composite), `map_injective_of_mono` (a monomorphism of group schemes is
injective on rational points) and `ofAut_refl_ad_one`.
