# The opposite length bound of the weak Jacquet modules from the ordinary one

In the proof of Proposition V.1.1 of J.-L. Waldspurger, *La formule de Plancherel pour les groupes
p-adiques, d'après Harish-Chandra*, J. Inst. Math. Jussieu 2 (2003), printed p. 289, two
length bounds are needed. The weak Jacquet module `V^w_{P'}` of `V = I_P^G E` and the weak
Jacquet module `V̌^w_{P̄'}` of its smooth dual must each have length at most `|W(M'|G|M)|`. The
source proves the bound for `V^w_{P'}` with Lemma III.3.3 and says "Idem pour α̌" for the second.
The module `RationalWeakExpansionRegularDecompositionSteps` states both bounds together as
`WeakJacquetRegularLengthStatement`.

This module proves that the second bound follows from the first. It derives the second bound by
duality instead of repeating the source's argument: the Casselman pairing identifies
`V̌^w_{P̄'}` with the smooth dual of `V^w_{P'}`, and passing to the smooth dual does not increase
the length of the unitary weight part. The module contains:

- general results on lengths of smooth duals and unitary weight parts;
- the statement `WeakJacquetRegularOrdinaryLengthStatement`, which is the first half of
  `WeakJacquetRegularLengthStatement`;
- the theorem `weakJacquetRegularLength_of_ordinary`, which derives
  `WeakJacquetRegularLengthStatement` from it.

The module does not prove `WeakJacquetRegularOrdinaryLengthStatement`.

## Length of the smooth dual

`length_smoothContragredient_le` (namespace `Langlands.HarishChandraSchwartz`). Let `G` be a
topological group in which every open subgroup contains a compact open subgroup
(`CompactOpenCofinal G`), and let `ρ` be an admissible complex representation of `G`. Then the
length of the smooth contragredient of `ρ`, as a module over `MonoidAlgebra ℂ G`, is at most the
length of `ρ`.

If `ρ` has infinite length the bound is trivial. If `ρ` has finite length, the private lemma
`module_contragredient_length` shows that the two lengths are equal. It argues by induction on
the finite-length predicate `IsFiniteLength`: a module of finite length is zero, or it has a
submodule of finite length with simple quotient. In the second case:

- `isAdmissible_iff_of_shortExact` makes the submodule and the simple quotient admissible;
- the smooth dual of the short exact sequence is again short exact. Injectivity is
  `contragredientMap_injective_of_surjective`, surjectivity is
  `contragredientMap_surjective_of_injective_of_compact_cofinal`, and exactness in the middle is
  `contragredientMap_exact_of_surjective`;
- the smooth dual of the irreducible admissible quotient is irreducible
  (`SmoothRep.isIrreducible_contragredient_iff`);
- lengths add along both sequences (`Module.length_eq_add_of_exact`).

This induction adapts the proof of `SmoothRep.contragredient_hasFiniteLength` in
`Langlands.Representation.Smooth.Contragredient.FiniteLengthProof` so that it tracks lengths.
To pass from `ρ` to its module, the proof uses the bijective intertwiner from `ρ` to the
representation of its module over the group algebra. The contragredient map of this intertwiner
is surjective, which gives the inequality (`Module.length_le_of_surjective`).

## Orthogonality of weight spaces

In this section `M` is a weakly locally compact nonarchimedean topological group, `A` is a
commutative group, `j : A →* M` has central image, and weight spaces are taken along `j`.

- `smoothDual_apply_eq_zero_of_generalizedWeightSpace`. Let `σ` be smooth, `ℓ` a smooth functional
  in the generalized weight space of `ψ` of the smooth contragredient, and `v` in the generalized
  weight space of `χ` of `σ`. If `ψ(t) χ(t) ≠ 1` for some `t ∈ A`, then `ℓ(v) = 0`.

  Proof. There are `d₁` and `d₂` with `(σ̌(j t) − ψ(t))^{d₁} ℓ = 0` and
  `(σ(j t⁻¹) − χ(t⁻¹))^{d₂} v = 0`. Since `σ̌(g)ℓ = ℓ ∘ σ(g⁻¹)`, `ℓ` vanishes on the image of
  `(σ(j t⁻¹) − ψ(t))^{d₁}`. As `ψ(t) ≠ χ(t)⁻¹ = χ(t⁻¹)`, the polynomials `(X − ψ(t))^{d₁}` and
  `(X − χ(t⁻¹))^{d₂}` are coprime. Write `g = σ(j t⁻¹)` and evaluate a Bézout identity
  `(X − ψ(t))^{d₁} u + w (X − χ(t⁻¹))^{d₂} = 1` at `g`. This gives
  `v = (g − ψ(t))^{d₁} (u(g) v) + w(g) ((g − χ(t⁻¹))^{d₂} v)`. The second term is `0` and `ℓ`
  vanishes on the first, so `ℓ(v) = 0`.
- `smoothDual_apply_eq_zero_of_unitary_nonunitary`. Let `σ` be smooth. A functional in the unitary
  weight part of the smooth contragredient vanishes on the nonunitary weight part of `σ`. If `ψ`
  is unitary and `χ` is not, some `t` has `ψ(t) χ(t) ≠ 1`: otherwise `|χ(a)| = |ψ(a)|⁻¹ = 1` for
  every `a`.
- `unitaryDualRestriction`: restricting functionals gives an intertwiner from the unitary weight
  part of the smooth contragredient of `σ` to the smooth contragredient of the unitary weight part
  of `σ`. By `unitaryDualRestriction_injective` it is injective when `σ` is admissible. Indeed,
  `σ` is then the direct sum of its unitary and nonunitary weight parts
  (`isCompl_unitaryWeightPart`), and the functionals vanish on the nonunitary part.
- `length_unitaryWeightPart_smoothContragredient_le`: for `σ` admissible, the unitary weight part of the smooth contragredient of `σ` is no longer than the
  unitary weight part of `σ` (lengths over `MonoidAlgebra ℂ M`). The unitary weight part of `σ`
  is admissible as a subrepresentation of `σ`. By `compactOpenCofinal_of_nonarchimedean` (module
  `RationalWeakExpansionRegularDecompositionSteps`), compact open subgroups of `M` are cofinal. The
  bound follows from the injectivity of `unitaryDualRestriction` and `length_smoothContragredient_le`.
- `length_unitaryWeightPart_le_of_injective`: an injective intertwiner `σ → τ` restricts to an
  injective intertwiner of unitary weight parts (`selectedWeightMap`), so the unitary weight part
  of `σ` is no longer than that of `τ`.

## The opposite Jacquet module

`length_unitaryWeightPart_opposite_le`. Let `D` be stable pairing data for `G`, with `D.M`
nonarchimedean and weakly locally compact, and let `j : A →* D.M` have central image. Let `ρ` be
a smooth representation with `D.Admits ρ`, and let `δ : D.M →* ℝ≥0ˣ` have open kernel. Suppose
the ordinary normalized Jacquet module
`Jord = normalizedActionOfModulus ρ D.Nbar D.M D.hMNbar δ` is admissible: the `D.Nbar`-coinvariants
of `ρ`, twisted by `δ^{-1/2}`. Let `Jopp = D.oppositeNormalizedAction ρ δ` be the
`D.N`-coinvariants of the smooth contragredient of `ρ`, twisted by `δ^{1/2}`. Then the unitary
weight part of `Jopp` is no longer than that of `Jord`.

Proof. `StablePairingData.exists_isStablePairing` gives a stable pairing `b`.
`StablePairingData.IsStablePairing.exists_equiv` (module
`Langlands.Representation.Jacquet.StablePairingProof`) is applied with the identity of `D.M` and
the mutually inverse twists `δ^{1/2}` and `δ^{-1/2}`. It gives an equivalence from `Jopp` to the
smooth contragredient of `Jord`. Then `length_unitaryWeightPart_le_of_injective` and
`length_unitaryWeightPart_smoothContragredient_le` bound the length.

## Statement and reduction

These are in namespace `Langlands.HarishChandraSchwartz.WeakExpansion`. The setting and notation
are those of `WeakJacquetRegularLengthStatement` (module
`RationalWeakExpansionRegularDecompositionSteps`). `D = standardCasselmanPairingData …` and
`j = standardComponentHom hA` is the inclusion of the split component `A(F)` of `M'`. `Jord` is
the normalized action of `M'(F)` on the coinvariants of the induced representation along `D.Nbar`,
the radical of `P'`, with `δ = standardRadicalModulus`. `Indices` is `WeylIndex`, Waldspurger's
`W(M'|G|M)`.

- `WeakJacquetRegularOrdinaryLengthStatement`. Assume `π` is square integrable modulo the split
  centre, `χ` is a regular unitary twist, the compact-open normal basis is adapted and the induced
  representation is admissible. Then the unitary weight part of `Jord` has length at most
  `Nat.card Indices` as a module over `MonoidAlgebra ℂ M'(F)`. This is the first conjunct of
  `WeakJacquetRegularLengthStatement`, with the same hypotheses and binders. In the source it is
  the bound obtained for `α` from Lemma III.3.3 (printed p. 268), with Lemma III.3.2 for
  square-integrable `π`.
- `weakJacquetRegularLength_of_ordinary`: `WeakJacquetRegularOrdinaryLengthStatement` implies
  `WeakJacquetRegularLengthStatement`. The first conjunct is the hypothesis. The second conjunct
  is `length_unitaryWeightPart_opposite_le` applied to the induced representation, followed by
  the first conjunct. The three inputs of that theorem come from the following results:
  - `standardCasselmanPairingData_admits` gives `D.Admits` for the admissible induced
    representation;
  - `isOpen_ker_standardRadicalModulus` gives the open kernel of the radical modulus;
  - the first half of `standardCasselmanPairingData_normalizedActions_isAdmissible` gives the
    admissibility of `Jord`.
