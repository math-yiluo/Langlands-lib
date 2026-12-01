# Proof that a finite-kernel homomorphism to a split semiabelian group forces a split semiabelian presentation

`Langlands.AbelianScheme.finiteKernelSplitSemiabelian` proves
`FiniteKernelSplitSemiabelianStatement` in every universe `u`: over an
algebraically closed field `k`, a smooth, quasi-compact, connected
commutative group scheme `G` with a homomorphism `φ : G ⟶ G'` of finite
scheme-theoretic kernel to a group `G'` that has a
`SplitSemiabelianPresentation` has a `SplitSemiabelianPresentation` itself.

The module also proves two auxiliary results in the namespace
`Langlands.AbelianScheme.FiniteKernelSplitSemiabelian`.

## Lifting to the kernel

`exists_lift_kernel` works over an arbitrary base scheme `S`. For
homomorphisms of group schemes `w : U ⟶ G` and `f : G ⟶ H` whose composite
of underlying morphisms `w.hom.hom ≫ f.hom.hom` is the unit morphism `1`,
it gives `v : U ⟶ GroupScheme.kernel f` with `v ≫ kernelι f = w`. The
kernel is the pullback of `f` along the unit homomorphism
`kernelUnit H` from the trivial group (`Langlands/AbelianScheme/Kernel.lean`),
and `v` is the pullback lift of `w` and the unique homomorphism from `U` to
the trivial group. The required square commutes because the unit morphism
`1` is the morphism to the terminal object followed by the unit of `H`.

## Affine groups map trivially to proper groups

`comp_eq_one_of_isProper` assumes that `k` is algebraically closed, that
`H` is a smooth affine group scheme over `k` with connected underlying
space, and that `P` is a group scheme proper over `k`. For every
homomorphism `f : H ⟶ P`, every scheme `T` over `k` and every `T`-point
`g` of `H`, it proves `g ≫ f.hom.hom = 1`. This is the principle of
Milne's Example 8.4 that a smooth connected affine group has no nontrivial
image in an abelian variety. The proof runs as follows.

1. `H` is affine, so `f` is quasi-compact, and `H` is reduced because it
   is smooth over a field (`isReduced_of_smooth_over_field`).
2. The schematic image `SchematicImageOver.fieldGroup f`
   (`Langlands/GroupScheme/FieldHomImage.lean`) is a group scheme. Its
   inclusion into `P` is a closed immersion, so it is proper over `k`.
   The projection `fieldGroupProjection f` from `H` onto it is flat,
   surjective and quasi-compact (`fieldGroupProjection_fppf`), and
   followed by the inclusion it equals `f`
   (`fieldGroupProjection_inclusion`).
3. The kernel inclusion `kernelι f` is a closed immersion, since `P` is
   separated over `k`, and its range is normal
   (`HopfPrimitive.isNormal_range_kernelι`). `normalSubgroupQuotient`
   gives a homomorphism `r : H ⟶ R` to an affine group `R` that is an
   fppf quotient with kernel range equal to the range of `kernelι f`.
4. Two `T`-points of `H` with the same image in the schematic image have
   the same image under `f`, so their quotient lies in the range of
   `kernelι f`.
5. `comp_eq_one_of_proper_homogeneousQuotient`
   (`Langlands/GroupScheme/NormalProperQuotient.lean`) applies to `r` and
   the projection onto the proper schematic image: `g ≫ r.hom.hom = 1`.
   So `g` lies in the range of `kernelι r`, which equals the range of
   `kernelι f`, and `mem_range_kernelι_iff` gives `g ≫ f.hom.hom = 1`.

## The main proof

Let `P'` be the given presentation of `G'`, with abelian quotient map
`q'` and torus isomorphism `P'.torusIso`.

1. Chevalley's theorem `commutativeChevalley`
   (`Langlands/AbelianScheme/CommutativeChevalleyProof.lean`) gives an
   abelian scheme `A` and a smooth surjective homomorphism `q : G ⟶ A`
   whose scheme-theoretic kernel `K` is smooth, affine over `k` and
   connected.
2. `SplitSemiabelianPresentation.ofTorusKernel`
   (`Langlands/AbelianScheme/SemistableReductionConstruction.lean`) turns
   `q` into a split semiabelian presentation of `G` once `K` is a torus.
   By `noUnipotentSubgroupTorus` (Milne's Corollary 17.25) it suffices to
   show that every closed subgroup `u : U ⟶ K` with `U` smooth, connected
   and unipotent has trivial range. Such a `U` is affine over `k`,
   because `u` is a closed immersion into the affine `K`.
3. Let `ιK` be the inclusion of `K` in `G` and let
   `w = u ≫ ιK ≫ φ : U ⟶ G'`. The abelian scheme `P'.quotient` is
   proper, so `comp_eq_one_of_isProper` shows that the underlying morphism of
   `w ≫ q'` is the unit morphism, and `exists_lift_kernel` factors `w` through the kernel of
   `q'`.
4. That kernel is isomorphic to the split torus of rank `P'.torusRank`,
   through the group isomorphism underlying `P'.torusIso`, so it is a
   split torus (`IsSplitTorus.of_iso`, `isSplitTorus_splitTorus`). A
   homomorphism from a unipotent group to a split torus sends every point
   to the unit (`IsUnipotent.comp_eq_one_of_isSplitTorus`), hence the
   underlying morphism of `w` is the unit morphism.
5. By `exists_lift_kernel` again, `u ≫ ιK` factors through the kernel of
   `φ` as `v₂`. That kernel is finite over `k`, hence proper, so
   `comp_eq_one_of_isProper` shows that `v₂` sends every point to the
   unit. Thus `y ≫ u.hom.hom ≫ ιK.hom.hom = 1` for every `T`-point `y` of
   `U`. Since `ιK` is a monomorphism, `y ≫ u.hom.hom = 1`, so the range
   of `u` is trivial.

## Sources

- J. S. Milne, *Algebraic Groups* (Cambridge, 2017): Example 8.4
  (printed p. 149), abelian varieties have no nontrivial smooth connected
  affine subgroups; Theorem 8.27 (printed p. 154), the Barsotti–Chevalley
  theorem; Corollary 17.25 (printed p. 359), a smooth connected affine
  group over an algebraically closed field with no nontrivial connected
  unipotent subgroup variety is a torus.
- The argument outlined on the page of `FiniteKernelSplitSemiabelianStatement`
  is followed. Where that outline decomposes the affine kernel as a product
  of a torus and a unipotent group, the proof here applies Corollary 17.25
  directly to the kernel and shows that each smooth connected unipotent
  closed subgroup is trivial.
