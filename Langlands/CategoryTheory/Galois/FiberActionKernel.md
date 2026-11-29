# Automorphisms of a fibre functor acting trivially on fibres

Let `F : C ⥤ FintypeCat` be a functor. Its automorphism group `Aut F` acts on each fibre
`F.obj X` through Mathlib's `MulAction (Aut F) (F.obj X)`. The module
`Langlands.CategoryTheory.Galois.FiberActionKernel` studies the kernels of these actions: it
shows how triviality of the action passes along the finite operations of a pre-Galois category,
and how this transfers the unique-Sylow condition of `Langlands.GroupTheory.UniqueSylow` to the
images of a subgroup of `Aut F` in the permutation groups of the fibres. This is the group theory
behind Katz's remark that coverings whose geometric monodromy group has a unique `p`-Sylow
subgroup are stable under the operations of a Galois category (Katz 1986, (1.3.1)–(1.3.3),
pp. 74–76).

## Definitions

- `FixesFiber F σ X`: the automorphism `σ` of `F` fixes every point of `F.obj X`.
- `fixesFiber_iff_toPermHom_eq_one`: equivalently, the image of `σ` in the permutations of
  `F.obj X` (`MulAction.toPermHom`) is the identity.
- `fiberKernel F X`: the kernel of `MulAction.toPermHom (Aut F) (F.obj X)`, that is, the subgroup
  of automorphisms of `F` acting trivially on `F.obj X`.
- `mem_fiberKernel_iff`: `σ ∈ fiberKernel F X` exactly when `FixesFiber F σ X`.
- `fiberKernel_normal`: `fiberKernel F X` is a normal subgroup of `Aut F`.

## Statements

For these, `C` is a pre-Galois category and `F` a fibre functor, except where noted.

- `fiberBinaryProductEquiv_apply`: Mathlib's identification `fiberBinaryProductEquiv` of
  `F.obj (X ⨯ Y)` with `F.obj X × F.obj Y` sends `z` to its images under the two projections.
- `exists_eq_map_inl_or_inr`: every point of `F.obj (X ⨿ Y)` is the image of a point of
  `F.obj X` or of `F.obj Y`.
- `fixesFiber_of_mono_prodLift`: if `prod.lift f₁ f₂ : X ⟶ E₁ ⨯ E₂` is a monomorphism and `σ`
  fixes the fibres of `E₁` and `E₂`, then `σ` fixes the fibre of `X`.
- `fixesFiber_of_epi_coprodDesc`: if `coprod.desc f₁ f₂ : E₁ ⨿ E₂ ⟶ X` is an epimorphism and `σ`
  fixes the fibres of `E₁` and `E₂`, then `σ` fixes the fibre of `X`.
- `fixesFiber_of_isTerminal`: every automorphism fixes the fibre of a terminal object.
- `fiberKernel_inf_le_of_mono_prodLift`: if `prod.lift f₁ f₂ : X ⟶ E₁ ⨯ E₂` is a monomorphism,
  then `fiberKernel F E₁ ⊓ fiberKernel F E₂ ≤ fiberKernel F X`.
- `fiberKernel_inf_le_of_epi_coprodDesc`: the same inclusion when
  `coprod.desc f₁ f₂ : E₁ ⨿ E₂ ⟶ X` is an epimorphism.
- `fiberKernel_eq_top_of_isTerminal`: the kernel for a terminal object is `⊤`.
- `subsingleton_sylow_map_toPermHom`: this statement holds for any category `C` and any functor
  `F`. Let `S ≤ Aut F` and let `p` be prime or zero. Suppose every `σ ∈ S` that fixes the fibres
  of `E₁` and `E₂` also fixes the fibre of `X`. If the images of `S` in `Equiv.Perm (F.obj E₁)`
  and `Equiv.Perm (F.obj E₂)` have unique Sylow `p`-subgroups, so does its image in
  `Equiv.Perm (F.obj X)`.

## Proofs

- **Products.** The fibre functor preserves finite limits. So `F.map (prod.lift f₁ f₂)` is
  injective, since it is a monomorphism of finite sets. The action is natural
  (`PreGaloisCategory.mulAction_naturality`), so it suffices that `σ` fixes the image of `x` in
  `F.obj (E₁ ⨯ E₂)`. That image is determined by its two projections
  (`fiberBinaryProductEquiv`), and `σ` fixes both.
- **Coproducts.** By `exists_eq_map_inl_or_inr`, every point of `F.obj X` comes from a point of
  `F.obj (E₁ ⨿ E₂)` (`surjective_on_fiber_of_epi`), and every such point comes from `E₁` or
  `E₂`. Naturality of the action finishes the argument.
- **Points of a coproduct.** The fibre functor composed with `FintypeCat.incl` preserves binary
  coproducts. Mathlib's criterion `Types.binaryCofan_isColimit_iff` then says that the two
  inclusions have complementary ranges.
- **Terminal objects.** `F.obj T` is terminal in `FintypeCat`, so any two maps into it from a
  one-point set agree.
- **Kernels.** `mem_fiberKernel_iff` unfolds membership in the kernel of `MulAction.toPermHom`
  to `FixesFiber`, and the three kernel statements are restatements of the corresponding
  `FixesFiber` statements. Normality holds because a kernel is normal.
- **Unique Sylow subgroups.** The image of `S` in `Equiv.Perm (F.obj Y)` is the range of
  `MulAction.toPermHom` restricted to `S`, and the kernel of that map consists of the elements
  that fix the fibre of `Y`. The hypothesis is then the kernel condition of
  `Langlands.GroupTheory.subsingleton_sylow_range_of_ker_le`, which applies because the
  permutation groups of the finite fibres are finite.
