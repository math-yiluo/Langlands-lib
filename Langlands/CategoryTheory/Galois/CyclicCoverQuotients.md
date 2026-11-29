# Connected quotients of a cyclic cover in a Galois category

Module `Langlands.CategoryTheory.Galois.CyclicCoverQuotients`, namespace
`Langlands.CategoryTheory.Galois`.

## Setting

`C` is a Galois category with a fibre functor `F : C ⥤ FintypeCat` (Mathlib's
`CategoryTheory.GaloisCategory` and `PreGaloisCategory.FiberFunctor`). `K` is a connected object
of `C`, `M` an additive group and `v : M → (K ⟶ K)` a family of endomorphisms with
`v 0 = 𝟙 K` and `v (a + b) = v a ≫ v b`. In the results below, `M` acts transitively on the
fibre: for all `x y : F.obj K` there is `m` with `F.map (v m) x = y`. The action need not be
free: some elements of `M` may act trivially on `F.obj K`.

## Results

- `map_map_eq_iff_of_isConnected`: for `f : K ⟶ E`, whether `F.map (v m)` fixes the image in
  `F.obj E` of a point of `F.obj K` does not depend on the point. The automorphism group
  `Aut F` acts transitively on the fibre of the connected object `K`
  (`FiberFunctor.isPretransitive_of_isConnected`), and its action commutes with `F.map (v m)` and
  `F.map f` (`PreGaloisCategory.mulAction_naturality`).
- `cyclicCoverKernel F v hv0 hvadd f x`: the additive subgroup of those `m` with
  `F.map f (F.map (v m) x) = F.map f x`; `mem_cyclicCoverKernel_iff` unfolds it.
- `map_map_eq_map_map_iff`: two translates `F.map (v a) x`, `F.map (v b) x` have the same image
  in `E` exactly when `-a + b` lies in `cyclicCoverKernel`.
- `map_eq_map_of_cyclicCoverKernel_eq`: if two morphisms `f : K ⟶ E`, `g : K ⟶ E'` have the
  same subgroup, then `F.map f z = F.map f z'` implies `F.map g z = F.map g z'`.
- `index_cyclicCoverKernel`: for a connected `E`, the index of `cyclicCoverKernel` is the
  number of points of `F.obj E`. The map `m ↦ F.map f (F.map (v m) x)` induces a bijection from
  the quotient of `M` by the subgroup onto `F.obj E`. It is surjective because a morphism into a
  connected object is surjective on fibres (`surjective_of_nonempty_fiber_of_isConnected`).
- `nonempty_iso_of_card_fiber_eq`: if moreover `M` is cyclic (`IsAddCyclic M`), two connected
  objects `E`, `E'` receiving morphisms `f : K ⟶ E`, `g : K ⟶ E'` and having fibres with the
  same number of points are isomorphic.

## Proof of `nonempty_iso_of_card_fiber_eq`

The two subgroups `cyclicCoverKernel` of `f` and of `g` have the same index, the common size of
the fibres. Two subgroups of a cyclic group with the same index coincide
(`IsAddCyclic.addSubgroup_eq_iff_index_eq`), so the two subgroups are equal. By
`map_eq_map_of_cyclicCoverKernel_eq`, the map `Φ : F.obj E → F.obj E'`,
`Φ (F.map f z) = F.map g z`, is then well defined (it is built with a section of the surjection
`F.map f`) and bijective. It commutes with `Aut F`, since `F.map f` and `F.map g` do. So `Φ` is
an isomorphism of `Aut F`-sets `(functorToAction F).obj E ≅ (functorToAction F).obj E'`
(`Action.mkIso`). As `functorToAction F` is fully faithful (Mathlib's `functorToAction_full`
together with faithfulness), it lifts to an isomorphism `E ≅ E'` (`Functor.preimageIso`).

## Origin

This is the uniqueness part of the Galois correspondence for quotients of a Galois object with
cyclic group. Classically, the connected quotients of `K` correspond to the subgroups of the
cyclic group acting on the fibre `F.obj K`, here the image of `M` in the permutations of
`F.obj K`. In terms of `M`, they correspond to the subgroups of `M` containing the kernel of its
action on `F.obj K`; each `cyclicCoverKernel` contains that kernel. Two subgroups of a cyclic
group with the same index coincide. The module proves only what is needed for the uniqueness
statement `nonempty_iso_of_card_fiber_eq`, not the full correspondence, and derives it from
Mathlib's formalisation of Galois categories, as recalled above. The statement is used for the Kummer covers of the punctured line, whose
connected quotients are again Kummer covers
(`Langlands.Correspondence.Laumon.KummerQuotients`).
