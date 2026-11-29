# Special covers through local monodromy

Katz's Main Theorem (1.4.1) (Katz 1986, p. 76; in the henselian form of Laumon 1987, (2.2.2),
p. 156) is stated as `SpecialCoverEquivalenceStatement` in
`Langlands.Correspondence.Laumon.SpecialCovers`. It says that pullback along the punctured end
`puncturedEndToGm k e : η_e → 𝔾_m` is fully faithful on the special covers relative to `e` and
that every finite étale cover of `η_e` is isomorphic to such a pullback. The module
`Langlands.Correspondence.Laumon.SpecialCoverMonodromy` states a group-theoretic form of that
theorem in terms of the local monodromy `ρ = gmLocalMonodromy k e` of
`Langlands.Correspondence.Laumon.TameCovers` (`SpecialCoverMonodromyStatement`). It then proves
the equivalence from this statement (`specialCoverEquivalence_of_monodromy`).

Katz's proof, pp. 76–79, is categorical: descent along `μ_N(K') ⋊ Gal(K'/K)` reduces the
theorem to Proposition (1.4.2) (`ArtinSchreierCoverComparisonStatement`). The statement here is a
group-theoretic formulation instead. By (1.3.3), pp. 75–76, the special coverings form a full
Galois subcategory of the finite étale coverings tame at zero. They are classified by a quotient
`π₁(𝔾_m)(special)` of `π₁(𝔾_m)(tame at 0)`. The two clauses below say, at the level of finite
quotients, that `ρ` maps the Galois group of the local field onto each quotient of `π₁(𝔾_m)`
acting on the fibre of a special covering, and that every open subgroup of the local Galois group
is cut out by such a quotient. This module derives the equivalence of categories from them.

## Supporting statements

- `pullbackFiberIso_hom_app_smul` (namespace `AlgebraicGeometry.Scheme.FiniteEtale`): for
  `f : X ⟶ Y` and a geometric point `s` of `X`, weil-conjectures' identification
  `pullbackFiberIso f s : F_s ∘ f^* ≅ F_{s ≫ f}` satisfies
  `(pullbackFiberIso f s).hom.app P (σ • y) = pullbackPathHom f s σ • (pullbackFiberIso f s).hom.app P y`.
  So it is equivariant along the induced map of fundamental groups `pullbackPathHom f s`.
- `puncturedEnd_connectedSpace`: the punctured end trait `puncturedEnd k e = Spec (endField k)`
  is connected. Its finite étale covers therefore form a Galois category, with the fibre functor
  at `fieldGeometricPoint (endField k) (endGenericClosure k)`.

## `SpecialCoverMonodromyStatement`

For a finite field `k` and an end `e`, write `F` for the fibre functor of the finite étale covers
of `𝔾_m` at `gmEndPoint k e` and `F'` for the fibre functor of the finite étale covers of `η_e`
at `fieldGeometricPoint (endField k) (endGenericClosure k)`. Write `Gal` for the Galois group of
`endGenericClosure k` over `endField k`. The statement asserts:

1. **image**: for every special cover `E` relative to `e` (`specialCover k e E`) and every
   `g : Aut F`, there is `σ ∈ Gal` with `g⁻¹ * ρ σ ∈ fiberKernel F E`, that is, `g` and `ρ σ`
   act in the same way on the fibre `F.obj E`;
2. **kernel**: for every finite étale cover `D` of `η_e`, there is a special cover `E` such that
   every `σ ∈ Gal` with `ρ σ ∈ fiberKernel F E` satisfies
   `fieldGaloisToAut (endField k) (endGenericClosure k) σ ∈ fiberKernel F' D`, that is, it acts
   trivially on the fibre of `D`.

Here `fiberKernel` is the kernel of the action of the automorphisms of a fibre functor on one
fibre (`Langlands.CategoryTheory.Galois.FiberActionKernel`). The statement holds for each
finite field `k` and each end `e`, in universe `u`.

## Proofs

- `pullbackFiberIso_hom_app_smul`: by definition, `pullbackPathHom f s σ` acts on a point `x`
  as `(pullbackFiberIso f s).hom ∘ σ ∘ (pullbackFiberIso f s).inv` (weil-conjectures'
  `pullbackPathIso`). Applied to `x = (pullbackFiberIso f s).hom.app P y`, the inverse cancels.
- `puncturedEnd_connectedSpace`: the spectrum of a field is connected (instance search).
- `specialCoverEquivalence_of_monodromy`: apply the comparison criteria of
  `Langlands.CategoryTheory.Galois.RestrictionComparison`. The functor is
  `Scheme.FiniteEtale.pullback (puncturedEndToGm k e)`. The isomorphism is
  `τ = pullbackFiberIso (puncturedEndToGm k e) x` for `x = fieldGeometricPoint (endField k)
  (endGenericClosure k)`, whose target is the fibre functor at `gmEndPoint k e = x ≫
  puncturedEndToGm k e`. The homomorphism is `h = pullbackPathHom (puncturedEndToGm k e) x`.
  By `pullbackFiberIso_hom_app_smul`, `τ` is equivariant along `h`. By definition
  `ρ = h ∘ fieldGaloisToAut`, and `fieldGaloisToAut` is bijective
  (`fieldGaloisToAut_isHomeomorph`). So the image and kernel clauses become the image and kernel
  conditions of the criteria, stated for elements of `Aut F'`. The closure properties needed by
  the criteria are those of `Langlands.Correspondence.Laumon.SpecialCoverClosure`: the terminal
  and initial covers are special, and special covers are closed under binary products, binary
  coproducts, subobjects and quotients. Full faithfulness comes from
  `map_bijective_of_forall_exists_mem_fiberKernel` and essential surjectivity from
  `exists_iso_of_forall_exists_mem_fiberKernel`.
