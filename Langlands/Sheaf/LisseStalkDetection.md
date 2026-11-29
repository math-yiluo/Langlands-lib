# Isomorphisms and short exact sequences of lisse sheaves detected on a stalk

Module `Langlands.Sheaf.LisseStalkDetection`, namespace
`AlgebraicGeometry.ProEtale.LisseMonodromy.IsEquivalenceAt`. Let `M` be a monodromy of lisse
`ℓ`-adic sheaves on a scheme `Y` (weil-conjectures's `AlgebraicGeometry.ProEtale.LisseMonodromy`)
which is an equivalence at a geometric point `t : Spec Ω̄ ⟶ Y`
(`AlgebraicGeometry.ProEtale.LisseMonodromy.IsEquivalenceAt`).

- `nonempty_iso_of_stalkEquiv`: two lisse sheaves whose stalks at `t` are identified by a linear
  isomorphism intertwining the monodromy representations are isomorphic. Fullness gives a
  morphism with that stalk map, and a morphism with bijective stalk map is an isomorphism
  (`isIso_of_bijective`).
- `epi_of_surjective`: on a locally Noetherian `Y`, a morphism of lisse sheaves with surjective
  stalk map at `t` is an epimorphism of `ℓ`-adic sheaves. Its cokernel is lisse
  (weil-conjectures's `AlgebraicGeometry.ProEtale.IsAdicLisseSheaf.kernel_cokernel`). The
  projection onto it has zero stalk map, hence is zero by faithfulness (`ext_of_lisseStalkMap`).
  This is the counterpart of weil-conjectures's `mono_of_injective`.
- `shortExact_of_lisseStalkMap`: on a locally Noetherian `Y`, take morphisms `a : A ⟶ B` and
  `b : B ⟶ C` of lisse sheaves. Suppose their stalk maps at `t` are injective and surjective,
  compose to zero, and every vector killed by the second is in the image of the first. Then
  `a.hom ≫ b.hom = 0` and the short complex is short exact. The composite has zero stalk map.
  Exactness is Mathlib's `ShortComplex.exact_iff_kernel_ι_comp_cokernel_π_zero`: kernel and
  cokernel are lisse, and the morphism `kernel b ⟶ cokernel a` has zero stalk map.
- `shortExact_of_stalkEquiv`: the same, with the stalk maps identified through linear
  isomorphisms of the stalks with vector spaces `V₁`, `V₂`, `V₃` to linear maps `f` and `g`
  with `0 → V₁ → V₂ → V₃ → 0` short exact.

Only faithfulness, fullness and the lisse kernels and cokernels are used. No exactness of the
stalk functor is needed. All declarations depend only on `propext`, `Classical.choice` and
`Quot.sound`.
