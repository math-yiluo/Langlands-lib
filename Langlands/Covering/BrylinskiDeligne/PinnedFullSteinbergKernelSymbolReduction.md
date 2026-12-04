# Reduction of the kernel symbol of the full pinned Steinberg group to the factors

The module `Langlands.Covering.BrylinskiDeligne.PinnedFullSteinbergKernelSymbolReduction`
derives `Langlands.Covering.BrylinskiDeligne.PinnedFullSteinbergKernelSymbolStatement` from four
statements, as the conditional theorem
`Langlands.Covering.BrylinskiDeligne.PinnedFullSteinbergKernelSymbol.pinnedFullSteinbergKernelSymbol_of`.
The four statements are hypotheses of that theorem; this file does not prove them.

## Result

Let `k` be a field, `G` a simply connected group scheme over `k` with a split pinning `p`, `M` a
Chevalley model of the pinned root datum and `Q` a Weyl-invariant integral quadratic form on the
cocharacters of the pinned torus. The statement asks for a homomorphism `φ` from the kernel of
the projection from the full Steinberg group (relations (A), (B), (B′)) to the rational points
of `G` to Milnor `K₂ k`, such that for every root `α` and all units `a, b`,

  `φ (d_α(a, b)) = {a, b} ^ Q(α^∨)`,

where `d_α(a, b) = h_α(a) h_α(b) h_α(ab)⁻¹` is the torus defect. The root system may be
reducible, may have components of rank one, and may be empty.

`pinnedFullSteinbergKernelSymbol_of` derives this statement in universe `u` from:

- `hrank1 : PinnedRankOneSteinbergStatement.{u, u}`: for one simple root, the kernel of the
  Steinberg projection is central and is identified with the symplectic symbol group
  `SymplecticSteinbergK2` by the torus defects of the simple root. The projection is a universal
  central extension over infinite fields.
- `hmats : PinnedHigherRankMatsumotoKernelStatement.{u}`: Matsumoto's identification of the
  kernel in rank at least two over infinite fields, by the torus defects at the long simple roots.
  The coefficient group is `SymplecticSteinbergK2` in type `C` and Milnor `K₂` otherwise.
- `hhr : PinnedHigherRankSteinbergUniversalStatement.{u, u}`: universality of the Steinberg
  projection in rank at least two.
- `hfull : PinnedFullSteinbergUniversalStatement.{u, u}`: universality of the full Steinberg
  projection over infinite fields.

Applied to proofs of these four propositions, the theorem gives
`PinnedFullSteinbergKernelSymbolStatement.{u}` with no further hypothesis.

## Proof

### Finite fields

If `k` is finite, every element of `MilnorK2 k` is `1` (`MilnorK2.eq_one_of_finite`, Milnor,
*Introduction to Algebraic K-Theory* (1971), Corollary 9.13, printed p. 78, PDF p. 82,
registered as `milnor-1971-introduction-algebraic-k-theory`), and `φ = 1` works.

### The form on a factor

From now on `k` is infinite. Choose `v ∈ k` outside `{0, 1, -1}`
(`Infinite.exists_notMem_finset`), so that `v` is a unit with `v² ≠ 1`. By `hfull`, the full
Steinberg projection is a universal central extension. Let
`D = hsc.almostSimpleProduct` be the decomposition of `G` into simply connected almost-simple
factors.

For a factor `i`, let `F = D.factorMaximalTorus … i` be the compatible maximal torus of the
factor, with root datum `R` from `rootDatumExistence`, and let `qᵢ = F.inducedPinning D hG p hR`
be the induced pinning. `cocharacterMap` carries a cocharacter `y` of the factor torus to
`y ≫ F.torusHom`. `factorForm` is `Q ∘ cocharacterMap`.

- `root'_apply_cocharacterMap`: a root `b` of the factor pairs with `y` as the ambient root
  `F.rootIndex … b` pairs with `cocharacterMap y`. This uses
  `F.torusHom ≫ p.rootDatum.root (F.rootIndex … b) = R.root b` (`rootIndex_restrict`).
- `F.coroot_comp_torusHom` (for simply connected `G`) says that `cocharacterMap` carries the
  coroot of `b` to the ambient coroot of `F.rootIndex … b`. Hence `cocharacterMap` intertwines
  the coreflection of `b` with the ambient coreflection. `factorForm` is therefore invariant
  under coreflections, which is Weyl invariance (`isWeylInvariant_iff_coreflection`).
- `factorForm_coroot`: `factorForm Q (R.coroot b) = Q (p.rootDatum.coroot (F.rootIndex … b))`.

### The homomorphism of one factor

`exists_factor_kernelHom` gives, for each factor `i`, a homomorphism `ψᵢ` from the kernel of the
full Steinberg projection to Milnor `K₂`. For every root `α` and all units `a, b`, `ψᵢ` sends
`d_α(a, b)` to `{a, b} ^ Q(α^∨)` if `α` belongs to the factor `i`, and to `1` otherwise.

1. Let `M₁ = qᵢ.chevalleyGroup` be a Chevalley model of the factor. The factor is almost simple,
   so its Cartan matrix on the base of `qᵢ` is indecomposable and its base is nonempty
   (`IsRootDatumOf.finiteIndecomposableCartan`).
2. Some Steinberg rank `r`, universality of `π₁ = pinnedSteinbergProjection qᵢ M₁ r`, and a
   homomorphism `φ₁` from its kernel to Milnor `K₂` satisfy
   `φ₁ (d'_b(x, y)) = {x, y} ^ factorForm Q (R.coroot b)` for every root `b` of the factor:
   - If the base has one element, `hrank1` gives the Matsumoto comparison on the simple root and
     universality. Restrict the comparison to the long simple roots.
     `PinnedSteinbergDefect.exists_normalized_kernelHom` with
     `SymplecticSteinbergK2.toMilnorK2` gives `φ₁`.
   - If the base has at least two elements, `hhr` gives universality and `hmats` gives the
     Matsumoto comparison at the long simple roots. In type `C` the coefficient group is
     `SymplecticSteinbergK2`, mapped by `toMilnorK2`. Otherwise it is Milnor `K₂`, mapped by the
     identity. Again `exists_normalized_kernelHom` gives `φ₁`.
3. `ψᵢ` is `CentralExtensionKernelTransfer.kernelHom` for `π₁`, `φ₁` and the projection
   `D.projection i` on rational points.
4. If `α` belongs to the factor `i`, it is `F.rootIndex … b` for a root `b` of the factor
   (`rootIndex_surjective`). `PinnedFullSteinbergFactorKernel.kernelHom_fullDefect_factor` gives
   the value `{a, b} ^ factorForm Q (R.coroot b)`, which is `{a, b} ^ Q(α^∨)` by
   `factorForm_coroot`. If `α` belongs to another factor,
   `PinnedFullSteinbergFactorKernel.kernelHom_fullDefect_other_factor` gives `1`.

### The product

The index set of factors is finite. `φ = ∏ᵢ ψᵢ` is a homomorphism into the commutative group
Milnor `K₂`. Its value at `d_α(a, b)` is `∏ᵢ (if α belongs to i then {a, b} ^ Q(α^∨) else 1)`.
Every root belongs to exactly one factor, so this is `{a, b} ^ Q(α^∨)`
(`MonoidHom.finsetProd_apply`, `Finset.prod_ite_eq`).

## Relation to the sources

Brylinski and Deligne, *Central extensions of reductive groups by K₂*, Publ. Math. IHÉS 94
(2001), 5–85 (registered as `brylinski-deligne-2001-central-extensions`), §11.1, printed p. 73,
(11.1.4)–(11.1.5): for the central extension by `K₂` attached to a Weyl-invariant quadratic
form `Q`, Steinberg's cocycle on the torus of the root `α` is
`c(α^∨(a), α^∨(b)) = Q(α^∨) {a, b}`. The homomorphism of the statement is the corresponding map
on the kernel of the Steinberg projection, with these values on the torus defects. Matsumoto
(Ann. Sci. École Norm. Sup. (4) 2 (1969), Corollary 5.11, printed pp. 30–31, registered as
`matsumoto-1969-sous-groupes-arithmetiques`) treats an irreducible root system over an
infinite field. The reduction of a simply connected group to its almost-simple factors, and the
transfer of each factor's homomorphism to the full Steinberg group by universality, are the
Library's assembly of these results. The transfer uses Steinberg's pullback of central
extensions (*Lectures on Chevalley Groups*, Chapter 7, fact (ix), printed p. 49, registered as
`steinberg-2016-lectures-chevalley-groups`).
