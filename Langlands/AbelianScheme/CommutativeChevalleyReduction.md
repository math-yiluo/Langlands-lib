# Chevalley's theorem for commutative groups from the affineness criterion

The module `Langlands.AbelianScheme.CommutativeChevalleyReduction` states and
proves that the affineness criterion implies Chevalley's theorem for smooth
connected commutative groups over algebraically closed fields. It does not
prove the affineness criterion.

## `CommutativeChevalleyReductionStatement`

The proposition is the implication

`CommutativeAffinenessCriterionStatement.{u} → CommutativeChevalleyStatement.{u}`.

- `Langlands.AbelianScheme.CommutativeAffinenessCriterionStatement` (module
  `Langlands.AbelianScheme.CommutativeAffinenessCriterionStatement`): over an
  algebraically closed field, a smooth, quasi-compact, connected commutative
  group scheme whose homomorphisms to abelian schemes are all zero is affine.
- `Langlands.AbelianScheme.CommutativeChevalleyStatement` (module
  `Langlands.AbelianScheme.CommutativeChevalleyStatement`): over an
  algebraically closed field, every smooth, quasi-compact, connected
  commutative group scheme `G` has a smooth surjective homomorphism onto an
  abelian scheme whose actual kernel is smooth, affine and connected.

The universe `u` is the same in both propositions.

## Source and provenance

Brian Conrad, *A Modern Proof of Chevalley's Theorem on Algebraic Groups*,
J. Ramanujan Math. Soc. 17 (2002), source ID
`conrad-2002-chevalley-algebraic-groups`; page numbers are those of the
author manuscript of April 2, 2002.

- Lemma 2.4 and its proof, p.4: over an algebraically closed field, if every
  algebraic group without non-constant maps to an abelian variety is linear,
  then Chevalley's theorem holds. The proof inducts on `dim G`. A
  non-constant `φ : G → A` is replaced by a faithfully flat homomorphism, and
  then `H = (ker φ)⁰_red`. `G/H → A` has finite kernel, so `G/H` is proper by
  Lemma 2.1. The induction gives `Γ ⊆ H` with `H/Γ` an abelian variety, and
  `G/Γ → G/H` is proper by Lemma 2.1 again.
- Lemma 2.1, p.3: a surjective homomorphism of algebraic groups has an
  fppf-local property `P` if and only if its kernel does.
- Lemma 2.3 and its proof, p.4: the shrinking of the target to the image.
- p.2: quotients of algebraic groups by closed normal algebraic subgroups.

The reduction statement is derived: it is Conrad's Lemma 2.4 for commutative
groups, with the affineness criterion as its hypothesis. The quotients that
Conrad takes from SGA 3 are supplied in the proof by the theorem
`exists_smooth_quotient_of_isCommMonObj` (module
`Langlands.GroupScheme.SmoothCommutativeSubgroupQuotient`): a smooth closed
subgroup of a commutative group scheme of finite type over a field is the
actual kernel of a smooth fppf homomorphism onto a separated group scheme of
finite type.

## Proof

The theorem `commutativeChevalleyReduction` proves the proposition. The Lean
proof replaces Conrad's induction on dimension by a minimality argument on
closed subsets.

1. **The family.** Fix `k` and `G` as in `CommutativeChevalleyStatement`. Call
   a closed subset `Z` of the underlying space of `G` *good* if it is the
   range of a closed subgroup `i : L ⟶ G` with `L` smooth and connected, for
   which there is a smooth fppf quotient `q : G ⟶ Q` by `range i`
   (`RelativeRoot.IsFppfQuotient`) with `Q` separated, of finite type and
   proper over `k`. The whole space is good: `exists_smooth_quotient_of_isCommMonObj`
   applied to `𝟙 G` gives a quotient, and it is proper by `isProper_of_quotient_top`
   (module `Langlands.GroupScheme.ProperQuotientTower`). The underlying space
   of `G` is Noetherian, so the closed subsets are well founded under strict
   inclusion, and there is a minimal good `Z₀`. Let `L`, `i`, `Q`, `q` be its
   witnesses.
2. **`L` is affine.** `L` is commutative (`isCommMonObj_of_mono`, module
   `Langlands.GroupScheme.CommutativeSubquotients`), smooth, quasi-compact and
   connected. If `L` were not affine, the affineness criterion would give an
   abelian scheme `B` and a nonzero homomorphism `ψ : L ⟶ B`. The theorem
   `exists_chevalleyKernelIdentityComponent` (module
   `Langlands.AbelianScheme.ChevalleyKernelIdentityComponent`) then supplies
   a smooth connected closed subgroup `j : H ⟶ L` that is not all of `L`
   (`Set.range j ≠ univ`). It also shows that every smooth fppf quotient of
   `L` by `range j` with separated finite-type target is proper. That is
   Conrad's step "`G/H → A` has finite kernel, so `G/H` is proper".
   `exists_smooth_quotient_of_isCommMonObj` gives such a quotient
   `r : L ⟶ R`, and also a quotient `qH : G ⟶ RH` by the composite `j ≫ i`. `isProper_of_tower` (module
   `Langlands.GroupScheme.ProperQuotientTower`) makes `RH` proper. This is
   Conrad's use of Lemma 2.1 for `G/Γ → G/H`. So the range of `j ≫ i` is
   good. It is the image under the injective map `i` of the proper subset
   `Set.range j`, hence strictly smaller than `Z₀`, contradicting
   minimality.
3. **Assembly.** `chevalley_of_affine_proper_quotient` turns `q` into the
   required homomorphism. `Q` is commutative by `isCommMonObj_of_fpqc`, smooth
   by `smooth_target_of_surjective_flat_hom`, connected as the image of `G`,
   and geometrically connected. For the last point,
   `IdentityComponent.FiniteType.isoOfIsOpenImmersion` identifies `Q` with its
   identity component `finiteTypeIdentityComponent Q`, which is geometrically
   connected. With properness this makes `Q` an `AbelianScheme`. The actual
   kernel of `q` and `L` represent the same subgroup functor, so they are
   isomorphic (`SubgroupFunctor.IsRepresentedBy.isoOfIsRepresentedBy`). The
   kernel is therefore smooth, affine and connected, and `q` is smooth and
   surjective.

The affineness criterion's hypothesis concerns homomorphisms of commutative
group schemes. `eq_zero_of_groupHom_eq_zero` converts its conclusion
`ψ ≠ 0`, taken in the additive group of homomorphisms of `CommGroupScheme`s,
into nonvanishing of the underlying group-object homomorphism.
