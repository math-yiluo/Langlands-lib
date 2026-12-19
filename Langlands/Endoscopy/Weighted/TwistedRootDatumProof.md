# The relative root datum of the twisted group with the torus `A_M̃` as a flat

This module proves `TwistedRootDatumStatement` (stated in
`Langlands.Endoscopy.Weighted.CentralizerArrangementInputs`) as the theorem
`Langlands.Endoscopy.Weighted.twistedRootDatum`.

Source: Waldspurger, *À propos du lemme fondamental pondéré tordu*, Math. Ann. 343 (2009),
§2.1 and p. 137. For twisted hyperspecial Levi data `T : TwistedLeviModel B U m` over a
non-archimedean local field `F`, with Levi subgroup `m : M → G` and twisting automorphism `δ`,
the statement asks for a split torus `i : A₀ → G` (a monomorphism) whose relative roots are
finite and carry reflection data, together with `LeviTorusData i m δ θ` whose real cocharacter
space is a flat `rootFlat i h₀` of the root arrangement of `A₀`. The space in question is
`𝔞_M̃ = X_*(A_M̃) ⊗ ℝ`. The proof takes for `A₀` the split subtorus of a maximal split torus
of `M` whose cocharacters are the fixed cocharacters of a suitable twist of `δ`, and shows that
`𝔞_M̃` is a flat of its root arrangement.

## Main declarations

In the namespace `Langlands.Endoscopy.Weighted.TwistedRootDatum`:

* `dynamicCentralizer_eq_torusCentralizer hT i ν hν`: for a split torus `i : T → G` of a smooth
  connected affine group and a cocharacter `ν` of `T` vanishing on no root
  (`IsGenericCocharacter i ν`), the dynamic centralizer of `ν` is the centralizer of `T`. The
  inclusion `⊇` is `torusCentralizer_le_dynamicCentralizer`. For `⊆`, by
  `le_torusCentralizer_of_le_dynamicCentralizer` it suffices that the dynamic centralizer of `ν`
  lies in the dynamic centralizer of every cocharacter of `T`; this follows from
  `dynamicCentralizer_le_of_weightSpace_zero_le`, since the zero weight space of `ν` is the zero
  weight space of `T` (`weightSpace_zero_genericCocharacter`).
* `comp_twist_of_isCentral hpres g hψ`: on a central homomorphism `ψ : H → M`, the twist
  `δ ≫ Int(g)` (for a point `g` of `M`) acts through `δM`.
* `cocharacter_cancel s h`: cocharacters of a torus with a monomorphism `s` to a group are
  determined by their composites with `s`.
* `twistedRootDatum_of_twistedComponent hG hM m hm δ δM hpres θ hA fM hfc hfix hZ hmax mk`:
  the core of the proof, stated without the local-field data. Its hypotheses: `m : M → G` is a
  closed subgroup of connected reductive groups; `δ` is an automorphism of `G` with
  `m ≫ δ = δM ≫ m`; `fM : A → M` is a central split torus fixed by `δM` whose centralizer in
  `G` is `M` (`hZ`); a positive multiple of every `δM`-fixed central cocharacter of `M` factors
  through `fM` (`hmax`); and every factorization `f ≫ i = fM ≫ m` through a torus `i : A₀ → G`
  yields `LeviTorusData i m δ θ` whose space is the image of `X_*(A) ⊗ ℝ` (`mk`). The conclusion
  is that of `TwistedRootDatumStatement` for `m`, `δ` and `θ`.

In the namespace `Langlands.Endoscopy.Weighted`:

* `twistedRootDatum : TwistedRootDatumStatement.{u, v}`.

## Proof of `twistedRootDatum_of_twistedComponent`

1. **A maximal split torus.** Choose a maximal split torus `s : S → M`
   (`exists_maximalSplitTorus`). Since `A` is central in `M`, it commutes with `S`, so
   `fM = f₁ ≫ s` for some `f₁ : A → S` (`IsMaximalSplitTorus.exists_factor_of_commute`). The
   centralizer of `s ≫ m` in `G` lies in the centralizer of `A`, which is `M`; hence `s ≫ m` is
   a maximal split torus of `G` (`IsMaximalSplitTorus.comp_of_torusCentralizer_le_range`).
2. **The twist.** By `exists_twist_fixed_generic` (module
   `Langlands.GroupScheme.Rational.FixedGenericCocharacter`) applied to `s` and `δM`, there is a
   rational point `g` of `M` such that `δM ≫ Int(g)` acts on `S` by an automorphism `σS`, and a
   `σS`-fixed cocharacter `z₁` of `S` vanishing on every root of `S` in `M`. Put
   `σ = δ ≫ Int(g)` on `G`; then `(s ≫ m) ≫ σ = σS ≫ s ≫ m`, and on central homomorphisms into
   `M` the automorphism `σ` acts through `δM` (`comp_twist_of_isCentral`).
3. **The torus `A₀`.** Let `L ⊆ X_*(S)` be the kernel of `ν ↦ ν ≫ σS - ν`, that is, the
   `σS`-fixed cocharacters. It has a linear retraction (`exists_retraction_ker`), so
   `IsSplitTorus.splitSubtorusRetract` realizes it as a split subtorus `R.hom : A₀ → S` with a
   retraction; set `i = A₀ → S → M → G`.
4. **`A` factors through `A₀`.** Every cocharacter `x ≫ f₁` of `S` coming from `A` is
   `σS`-fixed: `σ` acts on the central torus `A` through `δM`, which fixes `fM`. Hence
   `f₁ = f ≫ R.hom` for `f = f₁ ≫ R.retraction`
   (`SplitSubtorusRetract.retraction_hom_of_cocharacters`), and `f ≫ i = fM ≫ m`.
5. **Every root of `S` in `G` pairs nontrivially with `L`.** Choose a cocharacter `ζ` of `A`
   vanishing on no root of `A` (`IsSplitTorus.exists_genericCocharacter`). By
   `dynamicCentralizer_eq_torusCentralizer`, the dynamic centralizer of `ζ` in `G` is the
   centralizer of `A`, that is `M`; so by `relativeRoots_centralizer_factor` the roots of `S`
   in `M` are exactly the roots of `S` in `G` on which `ζ ≫ f₁` vanishes. A root of `S` in `G`
   therefore pairs nontrivially either with `ζ ≫ f₁ ∈ L` or, being a root in `M`, with
   `z₁ ∈ L`.
6. **Reflection data.** `fixedSubtorus_reflectionData` (module
   `Langlands.GroupScheme.Rational.FixedSubtorusReflections`), applied to the maximal split
   torus `s ≫ m` of `G`, the automorphism `σ` and the lattice `L`, shows that `i` is a
   monomorphism with finitely many relative roots and reflection data.
7. **The flat.** The hypothesis `mk` applied to `f` gives `LeviTorusData` whose space is the
   image of `X_*(A) ⊗ ℝ` in `X_*(A₀) ⊗ ℝ`. A central cocharacter `ν` of `A₀ → M` is
   `σS`-fixed, hence `δM`-fixed (step 2), so by `hmax` a positive multiple of it comes from `A`.
   Then `exists_rootFlat_eq_range` (module `Langlands.Endoscopy.Weighted.TwistedRootFlat`)
   identifies that image with a flat `rootFlat i h₀`.

## Proof of `twistedRootDatum`

Given twisted hyperspecial Levi data `T`, choose a `TwistedSplitComponent T`
(`TwistedLeviModel.nonempty_twistedSplitComponent`, module
`Langlands.Endoscopy.Weighted.TwistedSplitComponent`): the torus `A_M̃` with its central
embedding `S.fM` into `M`. Apply `twistedRootDatum_of_twistedComponent` with:

* `T.isConnectedReductive_ambient`, `T.isConnectedReductive_levi`, `T.isClosedSubgroup_hom`
  for `G`, `M` and `m`, and `T.preserves` for `m ≫ δ = δM ≫ m`;
* `S.split`, `S.central`, `S.fM_comp_δM` and `S.centralizer` for the torus `A_M̃`;
* `hmax` with multiplier `1`, from `S.factor`: every central cocharacter of `M` whose image in
  `G` is fixed by `δ` factors through `A_M̃` (a cocharacter fixed by `δM` has this property by
  `T.preserves`);
* `mk` from `TwistedSplitComponent.toLeviTorusData`, whose space is by definition the image of
  the real cocharacters of `A_M̃`.
