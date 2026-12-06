# The composition isomorphisms of derived pullbacks are monoidal

Module `Langlands.Correspondence.Laumon.DerivedPullbackCompTensor`, namespace
`Langlands.Henniart.Laumon`. It imports
`WeilConjectures.PoincareDuality.ProperProjectionComp`,
`WeilConjectures.SixFunctors.NearbyCycles.HomComp`,
`Langlands.Correspondence.Laumon.ChartConeTensor` and
`Langlands.Tactic.KernelCongr`.

For a coefficient ring object `Λ` on profinite sets and morphisms of schemes
`p : B₀ ⟶ B₁`, `q : B₁ ⟶ B₂`, `pq : B₀ ⟶ B₂` with `h : p ≫ q = pq`, the
Library's `leftDerivedUpperStarCompOfEq Λ h` is the composition isomorphism
of derived pullbacks of `Λ`-module objects on the pro-étale sites relating
`L(pq)^*` and `Lq^* ⋙ Lp^*`. The derived pullbacks are monoidal for the
derived tensor products (instance `derivedTensorMonoidalUpperStar`).

* `leftDerivedUpperStarCompOfEq_inv_app_tensor Λ h K M`: the inverse of the
  composition isomorphism commutes with the tensorators:

  `μ_{Lp^*}(Lq^* K, Lq^* M) ≫ Lp^*(μ_{Lq^*}(K, M)) ≫ c⁻¹(K ⊗ M)
    = (c⁻¹(K) ⊗ c⁻¹(M)) ≫ μ_{L(pq)^*}(K, M)`,

  where `c = leftDerivedUpperStarCompOfEq Λ h`.

This is the standard compatibility of the composition isomorphism
`(pq)^* ≅ p^* q^*` of pullbacks with the tensor products. It is used to compare the twists of vanishing cycles with
the arithmetic action (module
`Langlands.Correspondence.Laumon.ChartConeGaloisTensor`).

## Proof

After `subst h`, the isomorphism is `leftDerivedUpperStarComp Λ p q`. The
weil-conjectures lemma `leftDerivedUpperStarComp_δ` (module
`WeilConjectures.PoincareDuality.ProperProjectionComp`) states its
compatibility with the oplax structures `δ`; it is transported to the form
used here by `kexact`. Cancelling `δ` against `μ` (`Functor.Monoidal.μ_δ`)
gives the compatibility of its forward map with `μ`; cancelling the forward
maps (`Iso.hom_inv_id_app`, `tensorHom_comp_tensorHom`) gives that of its
inverse with `μ` of the composite `Lq^* ⋙ Lp^*`, which is unfolded by
`Functor.LaxMonoidal.comp_μ`.
