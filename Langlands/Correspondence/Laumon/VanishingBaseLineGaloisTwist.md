# Galois intertwining of the tensor twist of the strict-chart cones

Module `Langlands.Correspondence.Laumon.VanishingBaseLineGaloisTwist`,
namespace `Langlands.Henniart.Laumon`. It imports
`Langlands.Correspondence.Laumon.ChartConeGaloisTensor` and
`Langlands.Correspondence.Laumon.VanishingBaseLineTwist`.

Let `k` be a field, `f : X ⟶ Spec (endRing k)` a chart over the end trait,
`X^nr` its strict chart with projection `π : X^nr ⟶ X`, `i` and `j` the
inclusions of the strict special fibre and of the generic part (the model
`traitNearbyModel (endStrictRingHom k) f`), `Λ` a coefficient ring object,
`W₀` a complex on `Spec k`, `W = strictBaseLine f Λ W₀` its pullback to `X^nr`
(assumed dualizable, `hW`) and `B` a complex on `X`. Let `σ` be a Galois
automorphism whose action on the strict ring is compatible with
`endStrictRingHom k` (`hσ`), with induced automorphisms `g_σ`
of the strict chart (the total map of `traitNearbyModelGalois f σ hσ`,
assumed weakly étale as an instance) and `s_σ` of the strict special fibre.
The module `VanishingBaseLineTwist` defines the twist of the cones of
specialization `H = chartSpecializationCone Λ f h` by `Li^* W` as `tensorTwist`
of `chartConeTensorHom` along `g = μ⁻¹ : Lπ^*(B ⊗ W₀|_X) ⟶ Lπ^* B ⊗ W`.

* `tensorTwist_galois_of_eq f Λ h W₀ hW B σ hσ ha ha₀`: let `a` and `a₀` be
  maps `L(s_σ)^*(cone) ⟶ cone` on the third vertices of the cone triangles of
  `H` at `Lπ^* B` and at `Lπ^*(B ⊗ W₀|_X)`, typed as the third components of
  morphisms `L(s_σ)^*(H(K)) ⟶ H(K)`, and suppose that each is the exchange of
  the cone triangles of `genUnit` along `σ` followed by the cone map of the
  composition isomorphism `L(g_σ)^* Lπ^* ≅ Lπ^*` (`ha`, `ha₀`). Then the twist
  intertwines them with the action on `Li^* W`:

  `L(s_σ)^*(twist) ≫ μ⁻¹ ≫ (t_a ⊗ s_W) = t_{a₀} ≫ twist`,

  where `μ` is the tensorator of `L(s_σ)^*`, `t_a`, `t_{a₀}` are the maps
  transported from `a`, `a₀` to the chosen vanishing cycles
  (`H.transportHom`) and
  `s_W = pullbackSquareComparison Λ (traitNearbyModelGalois f σ hσ).commSq_i
  ≫ Li^*(c⁻¹)` is the action on `Li^* W` (`specialFibreAction` written out).

The hypotheses `ha`, `ha₀` are the form in which the Library computes the
arithmetic action on the strict-chart cones
(`chartActTriangle_hom₃_eq_galoisExchange`, module `ChartConeMapExchange`);
the module `Langlands.Correspondence.Laumon.VanishingBaseLineGalois` combines
the two. The statement is the compatibility of the twist of vanishing cycles
by `Li^* W` with the arithmetic action. SGA 7 XIII (2.1.2.4), printed p. 100,
gives the specialization triangle; this equivariant comparison under tensoring
by a dualizable complex from the base is not stated there and follows from the
functorial cone tensor comparison and its compatibility with exchange. Laumon
(1987), (2.5.2), printed p. 165, where the projections of the punctured traits
are pulled back along an extension of the base field, is the context in which
such twists are used.

## Proof

After substituting `ha`, `ha₀`, the statement is the conclusion of
`tensorTwist_intertwining` (module `DerivedConeTensorTwistIntertwining`) for
`L = L(s_σ)^*`, `s = s_W` and `a' = ex(Lπ^* B ⊗ W)₃ ≫ T(μ_{L(g_σ)^*}⁻¹ ≫ (c⁻¹ ⊗ c⁻¹))₃`.
Its hypotheses are the two cone identities of the module
`ChartConeGaloisTensor` for the two (equal) specialization squares of the
model, the morphism of squares given by `σ` and the factorization
`strictChartGalois_projection σ hσ : g_σ ≫ π = π`
(`genMapExchange_compOfEq_map_hom₃` for `hg`,
`genMapExchange_compOfEq_tensor_hom₃` for `hd'`), and the invertibility of the
third component of `chartConeTensorHom` (`isIso_tensorComparison_hom₃`, with
the identifications of its first two components from `chartConeTensorHom_hom₁`
and `chartConeTensorHom_hom₂_eq`). The lemma is applied with `hkapply`
(module `Langlands.Tactic.KernelCongr`), whose conversions are checked by the
kernel.
