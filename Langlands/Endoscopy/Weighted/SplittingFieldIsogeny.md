# Differentials of torus maps between centralizers of matched vectors

The module `Langlands.Endoscopy.Weighted.SplittingFieldIsogeny` proves that a
map between the centralizer tori of two matched rational vectors, representing
a multiple of the rational comparison of characters, has as differential the
same multiple of the matching of Lie vectors.

Let `P₁`, `P₂` be Galois pinnings of `G₁`, `G₂` over `K`, `φ : Ω ≃ₐ[F] K` for
the separable closure `Ω` of `F`, and `ψ` a rational comparison of the based
root data `pinningDatum P₁` and `pinningDatum P₂` (`sepInt φ` is `φ.symm` as an
integral linear map). Let `V` and `W` be rational Lie vectors with

- `Ad(g₁)(V_K) = vec P₁ U` and `Ad(g₂)(W_K) = vec P₂ (toralTransport ψ K hK U)`,
- maximal tori `j₁ : T₁ → G₁`, `j₂ : T₂ → G₂` and isomorphisms
  `c₁`, `c₂` over `Ω` with the pinned tori satisfying
  `ConjugatesTori Ω jᵢ Pᵢ.inclusion (sepPoint φ gᵢ) cᵢ`,
- a map `f : T₁ ⟶ T₂` with `RepresentsMultiple e₁ e₂ ψ.pull n f` for the
  pulled-back charts `eᵢ = (sepDatum φ Pᵢ).weightEquiv.trans (chartPullback cᵢ)`,
- a rational vector `v` of `T₁` with `j₁(v) = V`.

`target_target_multiple` states `j₂(df(v)) = n • W`.

The proof works over `Ω` and descends by injectivity of the scalar extension of
Lie vectors (`Lie.lieKernelMapLinear_base_injective`). By
`extend_eq_chartVector` of `Langlands.Endoscopy.Weighted.SplittingFieldChart`,
`V_Ω` and `W_Ω` are chart vectors of `sepValues φ P₁ U` and of the moved
transport, and `toralTransport_postcomp` moves the transport from `K` to `Ω`.
Since `j₁` is a monomorphism, `v_Ω` is the realization of `sepValues φ P₁ U` in
the chart `e₁`; `target_lift_multiple` of
`Langlands.Endoscopy.Weighted.ToralChartMultiple` computes its image under
`df`, and `lieKernelMap_target` moves the scalar extension past `j₂` and `f`.
