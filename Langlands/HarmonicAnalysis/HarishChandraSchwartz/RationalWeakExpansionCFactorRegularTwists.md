# The unitary twists at which all signed c-factors are regular

This module belongs to the Lean form of Proposition V.1.1 of J.-L. Waldspurger, *La formule de
Plancherel pour les groupes p-adiques, d'après Harish-Chandra*, J. Inst. Math. Jussieu 2 (2003),
at a regular orbit point (printed pp. 289–290). Waldspurger works at a `G`-regular point `ω` of
the orbit. On printed p. 289 he uses Proposition IV.2.2 (printed p. 284) in two roles:

- clause (ii): the operator `c_{P'|P}(s, ω)`, rational in `ω`, is regular at the `G`-regular
  points of the orbit, and the maps `v ↦ v_s` and `v̌ ↦ v̌_s` are nonzero there;
- clause (i), applied in `M'`: the representations `I^{M'}_{M'∩s·P}(sω)` are irreducible.

The Lean development replaces the role of clause (ii): it assumes the regularity of the signed
c-factors explicitly, and it proves the nonvanishing of the two maps from lemmas on continued
intertwiners (`regularForwardJacquetMap_ne_zero` and `oppositeContinuedFactor_ne_zero`, used in
`RationalWeakExpansionMapsOn`). The signed c-factors are the two continued intertwiners from which
the maps are built; they are not the full operator `c_{P'|P}(s, ·)` between the product compact
pictures. A regular extension of that full operator is a separate input, quantified in the `On`
statements (see Theorems). Clause (i) is still used: the component maps rest on
`lowerInducedRegular` (module `RationalWeakExpansionLowerInducedRegularProof`), whose
irreducibility part applies the dynamic form of IV.2.2(i) inside `M'`,
`DynamicRegularUnitaryInduction.normalizedInduction_isIrreducible_of_unitary_regular` (module
`Langlands.Representation.Plancherel.DynamicRegularUnitaryInduction`).

This module defines the set of unitary
unramified twists at which, for every Weyl index, both signed continued c-factors are regular.
Membership in this set does not include regularity for the normalizer: that is membership in
`regularUnitaryTwists` (module `RationalWeakExpansionRegularIdentity`), which the `On` statements
assume separately. Under the remaining hypotheses of the `On` statements, the module derives the
component maps at every twist that is regular for the normalizer and lies in this set. It derives
the weak Jacquet decompositions at the same twists, with the ordinary length bound as a further
premise.

## Setting

Everything is in namespace `Langlands.HarishChandraSchwartz.WeakExpansion`, with the variables of
`RationalWeakExpansionMapsOn`. Among them:

- `G` is connected reductive over a nonarchimedean local field `F`, with maximal split torus `i`
  and generic cocharacter `ν`;
- `M = M_I` and `M' = M_{I'}` are standard Levi subgroups, with standard cocharacters `ζ` of `I`
  and `ζ'` of `I'`;
- `K` is a compact open subgroup of `G(F)` in Iwasawa position with respect to the minimal
  standard parabolic;
- `π` is an irreducible admissible representation of `M(F)`;
- `R` is a system of representatives of the Weyl indices `W(M'|G|M)`, with normalizer points
  `R.normalizer s` satisfying `R.normalizer s · M ⊂ M'` (`R.levi_le s`).

## Definition

`cFactorRegularTwists hG hi hν I I' hζ hζ' hKc hPK π R χ` holds for a unitary unramified twist `χ`
of `π` when `CFactorRegularAt hG hi hν I I' hζ hζ' (R.normalizer s) (R.levi_le s) K hKc hPK π χ`
holds for every Weyl index `s`. That predicate is defined in `RationalWeakExpansionCFactorRegular`.
It asks for two things at the parameter `x` of `χ`:

- the signed continued c-factor of `s` attached to `ζ'` and `π` is regular at `x`: some
  continued pair of its auxiliary standard integral is regular at the auxiliary parameter of `x`
  (`FactorRegularAt`);
- the signed continued c-factor of `s` attached to `−ζ'` and the contragredient of `π` is
  regular at `x⁻¹` in the same sense.

These two signed factors build the maps `v ↦ v_s` and `v̌ ↦ v̌_s` of Waldspurger's proof.
Membership says nothing about extensions of the full operator `c_{P'|P}(s, ·)`. Regularity
for the normalizer (`regularUnitaryTwists`) is a separate condition: for instance, when no Weyl
index exists, every twist lies in `cFactorRegularTwists`.

## Theorems

Both statements below are the `On` forms with `Q = cFactorRegularTwists …`. Each assumes square
integrability of `π` modulo the split centre, a simple root outside `I'`, special-vertex
compactness of `K`, lifts of the representatives in `K` and the source compact normalization.
Its conclusion is then asserted at every unitary twist `χ` with
`χ ∈ regularUnitaryTwists i ν I π.obj` and `cFactorRegularTwists … χ`. It holds there for every
family of extensions `C s : CExtensionAt … (PM s) χ` (module
`RationalWeakExpansionRegularPointInputs`) of the full operators `c_{P'|P}(s, ·)` on the product
compact pictures, regular at `χ`. It also holds for every adapted compact-open normal basis, given
admissibility of the induced representation. Such an extension consists of a polynomial numerator
and a regular denominator, nonzero at `χ`. On the interior of the convergence domain, the numerator
is the denominator times `c_{P'|P}(s, ·)` (`lowerCompactCFamily`). The value
`C.value = d(χ)⁻¹ N(χ)` of the extension at `χ` is the operator compared in the coefficient
identity. Membership in `cFactorRegularTwists` supplies the
regularity of the two signed continued factors, from which the component maps are built. The
extensions `C s` are a separate quantified input.

- `weakJacquetRegularMapsOn_cFactorRegularTwists`: `WeakJacquetRegularMapsOnStatement … Q` (module
  `RationalWeakExpansionRegularDecompositionSteps`) holds for `Q = cFactorRegularTwists …`. It is
  `weakJacquetRegularMapsOn_of_cFactorRegular` (module `RationalWeakExpansionMapsOn`) applied to
  the identity implication, since membership in `cFactorRegularTwists` is exactly its signed
  c-factor regularity hypothesis `hQ`.
- `weakJacquetRegularDecompositionOn_cFactorRegularTwists_of_ordinary`: if
  `WeakJacquetRegularOrdinaryLengthStatement` holds (module
  `RationalWeakExpansionRegularOrdinaryLength`), then `WeakJacquetRegularDecompositionOnStatement`
  (module `RationalWeakExpansionRegularOnPredicate`) holds for `Q = cFactorRegularTwists …`. The
  ordinary length bound stays a premise. The proof applies
  `weakJacquetRegularDecompositionOn_of_maps_length` (module
  `RationalWeakExpansionRegularDecompositionSteps`) to two inputs:
  - the component maps of the previous theorem;
  - the length bound `weakJacquetRegularLength_of_ordinary` (module
    `RationalWeakExpansionRegularOrdinaryLength`), which derives the bound for the opposite
    Jacquet module of the smooth dual from the ordinary one.
