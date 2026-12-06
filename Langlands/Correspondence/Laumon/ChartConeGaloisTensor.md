# Exchange of tensor comparisons with the composition isomorphisms of pullbacks

Module `Langlands.Correspondence.Laumon.ChartConeGaloisTensor`, namespace
`Langlands.Henniart.Laumon`. It imports
`Langlands.Correspondence.Laumon.ChartConeTensorExchange`,
`Langlands.Correspondence.Laumon.DerivedPullbackCompTensor` and
`Langlands.CategoryTheory.DerivedConeTensorTwistIntertwining`.

The setting is that of `ChartConeTensorExchange`: two specialization squares
`i₁, j₁` over `T₁` and `i₂, j₂` over `T₂`, a morphism of squares with weakly
étale `fT : T₂ ⟶ T₁`, `fS`, `fG` and commutative squares `sqi`, `sqj`, the
exchange `ex` of the cone triangles `T₁`, `T₂` of `genUnit` (written out as
`derivedConeTriangleExchange`, as in the definition of `genMapExchange`) and
the tensor comparisons `dₖ = unitConeTensorHom`. In addition both total spaces
lie over a base `X_b`, by `π₁ : T₁ ⟶ X_b` and `π₂ : T₂ ⟶ X_b` with
`hπ : fT ≫ π₁ = π₂`, and `c = leftDerivedUpperStarCompOfEq Λ hπ` is the
composition isomorphism between `Lπ₂^*` and `Lf_T^* Lπ₁^*`. For a complex `B`
on the base write `a_B = ex(Lπ₁^* B)₃ ≫ T₂(c⁻¹_B)₃`, the exchange at
`Lπ₁^* B` followed by the cone map of the composition isomorphism. For the
strict chart of a chart over the end trait and a Galois automorphism `σ`,
`a_B` is the action of `σ` on the cone of specialization of `B`
(`chartActTriangle_hom₃_eq_galoisExchange`, module `ChartConeMapExchange`).

* `genMapExchange_compOfEq_tensor_hom₃ Λ i₁ j₁ i₂ j₂ sqi sqj hπ B W`: for
  complexes `B`, `W` on the base,

  `μ⁻¹ ≫ (a_B ⊗ s_W) ≫ d₂(Lπ₂^* B, Lπ₂^* W)₃
    = Lf_S^*(d₁(Lπ₁^* B, Lπ₁^* W)₃) ≫ ex(Lπ₁^* B ⊗ Lπ₁^* W)₃ ≫
      T₂(μ_{Lf_T^*}⁻¹ ≫ (c⁻¹_B ⊗ c⁻¹_W))₃`,

  where `μ` is the tensorator of `Lf_S^*` and
  `s_W = pullbackSquareComparison Λ sqi ≫ Li₂^*(c⁻¹_W)` is the comparison
  from `Lf_S^* Li₁^* Lπ₁^* W` to `Li₂^* Lπ₂^* W`. For the automorphism of the
  strict chart induced by a Galois automorphism (identical source and target
  squares) it is `specialFibreAction`, the action on `Li^* W`.
* `genMapExchange_compOfEq_map_hom₃ Λ i₁ j₁ i₂ j₂ sqi sqj hπ B W`: with
  `a' = ex(Lπ₁^* B ⊗ Lπ₁^* W)₃ ≫ T₂(μ_{Lf_T^*}⁻¹ ≫ (c⁻¹_B ⊗ c⁻¹_W))₃`,

  `Lf_S^*(T₁(μ_{Lπ₁^*}⁻¹)₃) ≫ a' = a_{B ⊗ W} ≫ T₂(μ_{Lπ₂^*}⁻¹)₃`.

Specialized to identical source and target squares (`i₁ = i₂`, `j₁ = j₂`,
`π₁ = π₂`), these become the two hypotheses `hd'` and `hg` of the endofunctor
lemma `tensorTwist_intertwining` (module
`DerivedConeTensorTwistIntertwining`) for the twist of the cones of `B` by `W`
along `g = μ_{Lπ₁^*}⁻¹ : Lπ₁^*(B ⊗ W) ⟶ Lπ₁^* B ⊗ Lπ₁^* W`, with the three
maps `a_B`, `a_{B ⊗ W}` and `a'`; the module
`Langlands.Correspondence.Laumon.VanishingBaseLineGaloisTwist` applies them to
strict charts.

## Proof

`genMapExchange_compOfEq_tensor_hom₃`: the exchange identity
`genMapExchange_tensor_hom₃_unfolded` at `(Lπ₁^* B, Lπ₁^* W)` (module
`ChartConeTensorExchange`) has the form `μ ≫ Lf_S^*(d₁) ≫ ex = (ex ⊗ p) ≫ d' ≫ m`
with `m = T₂(μ_{Lf_T^*})₃`, which has the left inverse
`m' = T₂(δ_{Lf_T^*})₃`: `m ≫ m' = 𝟙` (`Functor.Monoidal.μ_δ`). The naturality of `d₂` on third vertices
(`tensorComparison_hom₃_naturality` at `c⁻¹_B`, `c⁻¹_W`) moves the cone maps
of the composition isomorphisms across `d₂`, and the cone map of
`μ⁻¹ ≫ (c⁻¹_B ⊗ c⁻¹_W)` splits as that of `δ` followed by that of
`c⁻¹_B ⊗ c⁻¹_W`. The algebraic lemma
`inv_comp_tensorHom_comp_eq_of_exchange` combines the three identities.

`genMapExchange_compOfEq_map_hom₃`: the naturality of the exchange at the map
`μ_{Lπ₁^*}⁻¹` gives
`Lf_S^*(T₁(μ⁻¹)₃) ≫ ex(Lπ₁^* B ⊗ Lπ₁^* W)₃ = ex(Lπ₁^*(B ⊗ W))₃ ≫ T₂(Lf_T^*(μ⁻¹))₃`.
The monoidality of the composition isomorphism
(`leftDerivedUpperStarCompOfEq_inv_app_tensor`, module
`DerivedPullbackCompTensor`), rearranged by `inv_comp_inv_comp_eq_comp_inv`,
gives
`Lf_T^*(μ_{Lπ₁^*}⁻¹) ≫ μ_{Lf_T^*}⁻¹ ≫ (c⁻¹_B ⊗ c⁻¹_W) = c⁻¹_{B ⊗ W} ≫ μ_{Lπ₂^*}⁻¹`,
which `map_hom₃_comp_map_hom₃_eq` turns into an identity of cone maps. The
lemma `comp_comp_eq_comp_comp_of_eq_of_eq` combines the two; it is applied
with `hkapply` (module `Langlands.Tactic.KernelCongr`).
