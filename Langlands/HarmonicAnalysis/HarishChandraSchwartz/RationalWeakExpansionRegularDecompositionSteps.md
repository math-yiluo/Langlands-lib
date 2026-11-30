# Reduction of the weak Jacquet decompositions at a regular point to component maps and a length bound

This module splits `WeakJacquetRegularDecompositionOnStatement` (module
`RationalWeakExpansionRegularOnPredicate`) into two statements. That statement is assertion (1)
in the proof of Proposition V.1.1 of J.-L. Waldspurger, *La formule de Plancherel pour les
groupes p-adiques, d'après Harish-Chandra*, J. Inst. Math. Jussieu 2 (2003), printed p. 289,
restricted to the regular unitary twists `χ` that satisfy a predicate `Q`. The two statements
follow Waldspurger's proof of (1) on the same page:

- the **component maps**: for each `s ∈ W(M'|G|M)` the map `v ↦ v_s` factors through the
  Jacquet module and gives a nonzero `M'`-map into an irreducible representation `τ_s` with
  unitary central character, the `τ_s` are pairwise non-isomorphic, and the coefficients of
  these maps are those of `c_{P'|P}(s, ω)`;
- the **length bound**: the unitary weight parts have length at most `|W(M'|G|M)|`. In the source
  this comes from Lemma III.3.3 (printed p. 268), the filtration of `(I_P^G π)^w_{P'}` with graded
  pieces `I^{M'}_{M'∩s·P}(s π^w_{M∩s^{-1}·P'})`, together with Lemma III.3.2: for square-integrable
  `π` only the pieces with `s·M ⊂ M'` are nonzero.

The module proves that these two statements imply `WeakJacquetRegularDecompositionOnStatement`
by the multiplicity-free product argument that the source cites. The module does not prove
the two statements. It begins with general results about unitary weight parts and smooth
contragredients that the reduction uses.

## General results

These are in namespace `Langlands.HarishChandraSchwartz`. `M` is a nonarchimedean topological
group that is weakly locally compact, `A` is a commutative group, and `j : A →* M` has central
image. The unitary weight part `unitaryWeightPart j hj ρ` and the projection
`unitaryWeightProjection j hj ρ hρ` onto it are taken along `j`.

- `compactOpenCofinal_of_nonarchimedean`: every open subgroup of `M` contains a compact open
  subgroup. A compact neighbourhood of `1` intersected with the given subgroup contains an open
  subgroup, and that subgroup is closed, hence compact.
- `smoothContragredient_family_irreducible_inequivalent`: if the `τ_s` are admissible,
  irreducible and pairwise inequivalent, their smooth contragredients are irreducible and pairwise
  inequivalent. Admissibility of the `τ_s` is a premise, used for both conclusions; the
  theorem does not conclude admissibility of the contragredients (that is
  `isAdmissible_smoothContragredient_of_compact_cofinal` in
  `Langlands.Representation.Smooth.Contragredient.AdmissibleDualityProof`). Irreducibility is
  `CompactSplitting.isIrreducible_smoothContragredient`. An equivalence of the contragredients of
  `τ_s` and `τ_t` gives one of the biduals (`smoothContragredientEquiv`). The biduals are
  equivalent to `τ_s` and `τ_t` because the canonical maps into the biduals are bijective
  (`CompactSplitting.smoothBidual_bijective_of_compact_cofinal`).
- `smoothContragredient_scalar`: if `j a` acts on `σ` by the scalar `ψ(a)`, it acts on the smooth
  contragredient by `ψ^{-1}(a)`.
- `norm_inv_character_eq_one`: the inverse of a unitary character `A →* ℂˣ` is unitary.
- `intertwiner_unitaryWeightProjection`: let `σ` be a representation on which `j a` acts by a
  unitary character `ψ(a)`. Then an intertwiner `f` from an admissible `ρ` to `σ` satisfies
  `f(unitaryWeightProjection x) = f(x)`. Indeed `x` is the sum of its projections to the
  unitary and nonunitary weight parts (`isCompl_unitaryWeightPart`), and `f` vanishes on the
  nonunitary part (`intertwiner_eq_zero_on_excludedWeights`).
- `exists_unitaryWeightPart_equiv_product`: the multiplicity-free identification. Assume:
  - `ρ` is admissible;
  - the `τ_s` (finitely many) are irreducible and pairwise inequivalent;
  - each `j a` acts on `τ_s` by a unitary character `ψ_s(a)`;
  - the intertwiners `f_s : ρ → τ_s` are nonzero;
  - the unitary weight part of `ρ` has length at most the number of indices.

  Then there is an equivalence `e` from the unitary weight part to the product of the `τ_s` with
  `e(unitaryWeightProjection x)_s = f_s(x)`. The proof restricts each `f_s` to the unitary weight
  part (`scalarTargetWeightRestriction`). By the previous result the restriction is nonzero.
  `multiplicityFreeProductMap` then makes the product of the restrictions bijective.
- `exists_unitaryWeightPart_pair_equiv_product`: the same for a pair. Let `α_s : ρ → τ_s` and
  `β_s : ρ' → τ_s^∨` be nonzero intertwiners with `ρ`, `ρ'` and the `τ_s` admissible. If both
  unitary weight parts have length at most the number of indices, there are equivalences `e`
  (onto the product of the `τ_s`) and `eDual` (onto the product of the smooth contragredients)
  with

  `⟨eDual(unitaryWeightProjection x')_s, τ_s(g) e(unitaryWeightProjection x)_s⟩ = ⟨β_s(x'), τ_s(g) α_s(x)⟩`

  for all `x`, `x'`, `s` and `g ∈ M`. The proof applies the previous result to `α` and, using
  the second and third results, to `β`.

## Statements

These are in namespace `Langlands.HarishChandraSchwartz.WeakExpansion`. The setting and
notation are those of `WeakJacquetRegularDecompositionStatement` (module
`RationalWeakExpansionRegularDecomposition`). `D = standardCasselmanPairingData …`. `Jord` is the
normalized action of `M'(F)` on the `D.Nbar`-coinvariants of the induced representation (`D.Nbar`
is the radical of `P'`). `Jopp` is the normalized action on the `D.N`-coinvariants of its smooth
contragredient (`D.N` is the opposite radical). `j = standardComponentHom hA` is the inclusion of
the split component `A(F)` of `M'`. `Indices` is `WeylIndex`, Waldspurger's
`W(M'|G|M) = W^{M'} \ {s ∈ W^G | s·M ⊂ M'}`.

- `WeakJacquetRegularMapsOnStatement … Q`. Its hypotheses are those of
  `WeakJacquetRegularDecompositionOnStatement … Q`: `π` square integrable modulo the split centre,
  `M'` proper, `K` special, `R` lifting into `K`, the common source normalization, `χ` a regular
  unitary twist with `Q χ`, regular extensions `C s` of `c_{P'|P}(s, ·)` at `χ`, an adapted
  compact-open normal basis, and the induced representation admissible. Under these hypotheses
  there are:
  - representations `τ_s` of `M'(F)`, one for each `s ∈ Indices`, which are admissible,
    irreducible and pairwise inequivalent;
  - characters `ψ_s` of `A(F)`, of absolute value `1`, with `τ_s(j a) = ψ_s(a)`;
  - nonzero intertwiners `α_s : Jord → τ_s` and `β_s : Jopp → τ_s^∨`;

  such that for every `v`, every smooth dual vector `ℓ`, every `m' ∈ M'(F)` and every `s`

  `⟨β_s(Jacquet class of ℓ), τ_s(m') α_s(Jacquet class of v)⟩ = γ(G|M') · lowerCompactCoefficient … (PM s) χ ((C s).value (compactTensor χ)⁻¹(v ⊗ ℓ)) m'`.

  In the source, `τ_s = I^{M'}_{M'∩s·P}(sω)` and `α_s`, `β_s` are induced by `v ↦ v_s` and
  `v̌ ↦ v̌_s` (printed p. 289). Waldspurger notes that these maps factor through the Jacquet
  modules, that they are nonzero (Proposition IV.2.2), that the `τ_s` are irreducible and
  pairwise non-isomorphic (Propositions IV.2.2 and III.4.1), and that their central characters
  are unitary. The coefficient identity is the definition of `c_{P'|P}(s, ω)` as `γ(G|M')^{-1}`
  times the tensor of these maps, as in the comparison on printed p. 290.
- `WeakJacquetRegularLengthStatement`. Assume `π` is square integrable modulo the split centre,
  `χ` is a regular unitary twist, the compact-open normal basis is adapted and the induced
  representation is admissible. Then the unitary weight parts of `Jord` and of `Jopp` both have
  length at most `Nat.card Indices` as modules over `MonoidAlgebra ℂ M'(F)`. The statement needs
  neither `Q` nor the extensions `C s`.

## Reduction

`weakJacquetRegularDecompositionOn_of_maps_length`: for every `Q`,
`WeakJacquetRegularMapsOnStatement … Q` and `WeakJacquetRegularLengthStatement` imply
`WeakJacquetRegularDecompositionOnStatement … Q`. The proof:

1. Introduce the data of the decomposition statement, then apply the maps statement to obtain
   `τ_s`, `ψ_s`, `α_s`, `β_s` and the coefficient identity. The length statement bounds both
   unitary weight parts.
2. Apply `exists_unitaryWeightPart_pair_equiv_product` with `ρ = Jord` and `ρ' = Jopp`; their
   admissibility is `standardCasselmanPairingData_normalizedActions_isAdmissible`. This gives
   `e`, `eDual` and the identity of matrix coefficients.
3. At the Jacquet classes of `v` and `ℓ` and at `g = leviRationalPointHomeomorph i ν I' m`, chain
   that identity with the coefficient identity of the maps statement.
