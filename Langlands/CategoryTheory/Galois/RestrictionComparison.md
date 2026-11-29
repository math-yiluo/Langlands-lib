# Comparing a functor of Galois categories through fundamental groups

Let `C` and `D` be Galois categories with fibre functors `F : C ⥤ FintypeCat` and
`F' : D ⥤ FintypeCat`, and let `Φ : C ⥤ D` be a functor. The module
`Langlands.CategoryTheory.Galois.RestrictionComparison` gives group-theoretic criteria for `Φ` to
be fully faithful on the objects with a property `P` and for every object of `D` to be isomorphic
to the image of an object with `P`. The data are an isomorphism `τ : Φ ⋙ F' ≅ F` and a
homomorphism `h : Aut F' →* Aut F` such that `τ` is equivariant:
`τ.hom.app X (σ • y) = h σ • τ.hom.app X y`. For base change of finite étale covers along a
morphism of schemes, these are the identification of geometric fibres and the induced map of
fundamental groups (weil-conjectures' `pullbackFiberIso` and `pullbackPathHom`). The criteria
translate statements about the images and kernels of fundamental groups into full faithfulness
and essential surjectivity, through the description of a Galois category as finite continuous
`Aut F`-sets. They are used for Katz's special coverings (Katz 1986, Main Theorem (1.4.1),
p. 76) in `Langlands.Correspondence.Laumon.SpecialCoverMonodromy`.

The two conditions, for a property `P` of objects of `C`, are:

- **image condition**: for every `E` with `P` and every `g : Aut F` there is `σ : Aut F'` with
  `g⁻¹ * h σ ∈ fiberKernel F E`, so `g` and `h σ` act in the same way on `F.obj E`;
- **kernel condition**: for every object `Y` of `D` there is `E` with `P` such that every
  `σ : Aut F'` with `h σ ∈ fiberKernel F E` lies in `fiberKernel F' Y`.

## Statements

- `injective_map_inl_and_inr`: for a fibre functor on a pre-Galois category, the coproduct
  inclusions `coprod.inl` and `coprod.inr` are injective on fibres.
- `fiberKernel_coprod_le`: in the same setting,
  `fiberKernel F (X ⨿ Y) ≤ fiberKernel F X ⊓ fiberKernel F Y`.
- `exists_smul_eq_of_mem_fiberKernel`: if `g⁻¹ * h σ ∈ fiberKernel F E`, then
  `h σ • x = g • x` for every point `x` of `F.obj E`.
- `map_bijective_of_forall_exists_mem_fiberKernel`: let `τ` be equivariant along `h`, let `P` be
  inherited by binary coproducts and satisfy the image condition. Then for all `E`, `E'` with `P`
  the map `φ ↦ Φ.map φ` from `E ⟶ E'` to `Φ.obj E ⟶ Φ.obj E'` is bijective.
- `exists_iso_of_forall_exists_mem_fiberKernel`: let `τ` be equivariant along `h`, and let `P`
  hold for `⊤_ C` and `⊥_ C` and be inherited by binary products, binary coproducts, subobjects
  and quotients. If `P` satisfies the image and the kernel conditions, then every object `Y` of
  `D` is isomorphic to `Φ.obj E` for some `E` with `P`.

## Proofs

- **Coproduct inclusions.** The fibre functor composed with `FintypeCat.incl` preserves binary
  coproducts. Mathlib's criterion `Types.binaryCofan_isColimit_iff` says that the inclusions of
  a coproduct of types are injective. The kernel inclusion follows by the naturality of the
  action along `coprod.inl` and `coprod.inr`.
- **Full faithfulness.** Injectivity: `τ` is natural, so `F'.map (Φ.map φ)` determines
  `F.map φ`, and `F` is faithful. Surjectivity: given `ψ : Φ.obj E ⟶ Φ.obj E'`, transport
  `F'.map ψ` along `τ` to a map `u : F.obj E → F.obj E'`. For `g : Aut F`, the image condition
  for `E ⨿ E'` gives `σ` with `g⁻¹ * h σ` in `fiberKernel F (E ⨿ E')`. Hence `g` and `h σ` act
  in the same way on `F.obj E` and on `F.obj E'`. Since `F'.map ψ` commutes with `σ` and `τ` is
  equivariant, `u` commutes with `h σ`, hence with `g`. By `exists_map_eq_of_smul_comm`
  (module `Langlands.CategoryTheory.Galois.KernelGeneration`) `u = F.map φ` for some `φ`. Then
  `F'.map (Φ.map φ) = F'.map ψ`, and `Φ.map φ = ψ` because `F'` is faithful.
- **Essential surjectivity.** Given `Y`, the kernel condition gives `E₀` with `P`. Write `q` for
  the action of `Aut F` on `F.obj E₀` (`MulAction.toPermHom`). The image condition gives, for
  every `g`, an element `s g` with `q (h (s g)) = q g`. By the kernel condition, `σ` and `σ'` act
  in the same way on `F'.obj Y` whenever `q (h σ) = q (h σ')`. So `g • y = s g • y` defines an
  action of `Aut F` on `F'.obj Y`. This action is trivial on the open subgroup of elements fixing
  every point of `F.obj E₀`, so it is continuous (`Action.trivialOnSet_le_isContinuous`).
  Mathlib's equivalence `functorToContAction F` gives an object `E` and an `Aut F`-equivariant
  bijection `F.obj E ≃ F'.obj Y`. Every element of `fiberKernel F E₀` acts trivially on
  `F'.obj Y`, hence on `F.obj E`, and `mem_of_fiberKernel_le` shows that `E` has `P`. Composing
  with `τ` gives a bijection `F'.obj (Φ.obj E) ≃ F'.obj Y`. It is `Aut F'`-equivariant, because
  `σ` and `s (h σ)` act in the same way on `F'.obj Y`. By `exists_map_eq_of_smul_comm`, the
  bijection and its inverse are `F'.map` of two morphisms. These are mutually inverse because
  `F'` is faithful.
