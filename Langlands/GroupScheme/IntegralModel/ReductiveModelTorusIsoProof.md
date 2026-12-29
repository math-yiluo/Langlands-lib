# Isomorphisms of reductive integral models adapted to integral maximal tori

The module `Langlands.GroupScheme.IntegralModel.ReductiveModelTorusIsoProof` proves
[`ReductiveModelTorusIsoStatement`](ReductiveModelTorusIsoStatement.md) in every universe
as `Langlands.GroupScheme.IntegralModel.reductiveModelTorusIso`.

It also proves the auxiliary lemma `Langlands.GroupScheme.splitTorus.hom_ext_exponentCharacter`.
Two homomorphisms between coordinate split tori `𝔾_m^I → 𝔾_m^{I'}` (finite `I`, `I'`) are
equal if they agree after composition with every exponent character `m : I' → ℤ` of the
target. The proof evaluates on points and uses the characters `Pi.single j' 1`, which
recover the coordinates.

## The statement

Let `F` be a nonarchimedean local field and `G`, `H` connected reductive groups over `F`.
Let `M`, `N` be smooth models of `G`, `H` over `𝒪[F]` with connected reductive special
fibres. Let `i : T → M` and `j : S → N` be closed embeddings of `𝒪[F]`-tori whose special
fibres are maximal tori. Suppose an isomorphism `f : G ≅ H` and an isomorphism of generic
fibres `τ : T_F ≅ S_F` satisfy `i_F ≫ f = τ ≫ j_F`. Then there is an isomorphism
`f' : G ≅ H` with `i_F ≫ f' = τ ≫ j_F` that extends to an isomorphism of the models `M ≅ N`.

## Proof

Write `A` for the valuation ring `fixedFieldIntegers F` of the maximal unramified extension
`L = inertiaFixedField F`. It is a henselian discrete valuation ring with algebraically
closed residue field, an algebraic closure of `𝓀[F]`. Write `p : Spec A → Spec 𝒪[F]` for
the structure map.

1. **Reductivity.** `IntegralModel.isReductive_of_reductive_localField` shows that `M` and
   `N` are reductive over `𝒪[F]`. Hence so are their base changes `M_A`, `N_A`
   (`IntegralModel.baseChange A L`).
2. **Splitting the tori.** `RelativeTorus.henselianSplitting` splits `T_A` and `S_A`,
   giving `eT : T_A ≅ 𝔾_m^I` and `eS : S_A ≅ 𝔾_m^{I'}`. Put `i' = eT⁻¹ ≫ i_A` and
   `j' = eS⁻¹ ≫ j_A`. These are closed subgroups, and they are fibrewise maximal tori by
   `isFibrewiseMaximalTorus_baseChange_of_residue`, which uses the maximality of the special
   fibres.
3. **Root data over `A`.** `localSplitDataOfFibrewiseMaximalTorus` gives reduced coordinate
   root data `P` of `(M_A, i')` and `Q` of `(N_A, j')`, with trivialized root lines.
4. **Comparison over `L`.** Let `σ = eT' ≫ τ_L ≫ eS'⁻¹ : 𝔾_{m,L}^I ≅ 𝔾_{m,L}^{I'}`.
   Here `eT' : 𝔾_{m,L}^I ≅ T_L` and `eS' : 𝔾_{m,L}^{I'} ≅ S_L` are the generic fibres of
   the splittings (`genericTorusIso`), and `τ_L` is the base change of `τ` to `L`. By
   `genericSplitTorusHom_baseChange` and the hypothesis on `f`,
   the base change `f_L` carries the generic split torus of `M_A` to that of `N_A` through
   `σ`. The groups `G_L`, `H_L` are connected reductive
   (`connectedReductiveFieldExtensionStatement`). The generic fibres of `P` and `Q` are root
   data of the split maximal tori over `L`. So `exists_rootDatumEquiv_of_torusCompatibleIso`
   gives an equivalence of root data induced by `σ`. Transported by
   `CoordinateRootDatum.equivOfFieldRealizationEquiv`, it becomes an equivalence
   `eqv : Q ≃ P` of coordinate root data whose weight map describes `σ` on exponent
   characters.
5. **Isomorphism Theorem over `A`.** Choose a base `b` of `P`
   (`SplitExistence.nonempty_base_int`) and let `b'` be its transport to `Q` along `eqv`.
   Use the trivialized root lines as pinnings. `affinePinnedIsomorphismTheorem` (see
   [AffinePinnedIsomorphismTheoremStatement](../Reductive/AffinePinnedIsomorphismTheoremStatement.md),
   an affine form of Conrad's Isomorphism Theorem) gives an isomorphism `φ : M_A ≅ N_A`
   and a torus isomorphism `τ'' : 𝔾_m^I ≅ 𝔾_m^{I'}`. These satisfy `i' ≫ φ = τ'' ≫ j'`,
   and `τ''` acts on exponent characters through `eqv`.
6. **The integral torus isomorphism.** `AffineSplitSurjection.baseChangeTorusHom_exponentCharacter`
   and `splitTorus.hom_ext_exponentCharacter` show that `τ''` base changes to `σ` over
   `L`. Hence `τ_A = eT ≫ τ'' ≫ eS⁻¹ : T_A ≅ S_A` is an isomorphism of the base-changed
   torus models (`torusSelfModel`) over `τ`. `Iso.valuationCoefficientEquiv` from
   [ValuedCoefficientDescent](ValuedCoefficientDescent.md) descends it to an isomorphism
   `τ_O : T ≅ S` over `𝒪[F]` whose generic fibre is `τ` and whose base change to `A` is
   `τ_A`. Therefore `i_A ≫ φ = (τ_O ≫ j)_A`.
7. **Descent of the group isomorphism.** `p` is flat, surjective and quasi-compact
   (`valuationInteger_fpqc`, see [ValuationIntegerCover](../Descent/ValuationIntegerCover.md)).
   `i` is a fibrewise maximal torus because its base change along `p` is one
   (`IsFibrewiseMaximalTorus.of_baseChange`). `𝒪[F]` is complete for its maximal ideal and
   has finite residue field. So `exists_torusIso_of_cover` from
   [TorusAdaptedCoverDescent](../Reductive/TorusAdaptedCoverDescent.md) applies to
   `U = Spec A`, the closed fibrewise maximal torus `i`, the homomorphism `k = τ_O ≫ j`
   and `Φ = φ`. It gives `Ψ : M ≅ N` over `𝒪[F]` with `i ≫ Ψ = τ_O ≫ j`.
8. **Conclusion.** Put `f' = M.genericIso⁻¹ ≫ Ψ_F ≫ N.genericIso`. By construction `Ψ`
   is an isomorphism of models over `f'`. Taking generic fibres of `i ≫ Ψ = τ_O ≫ j` and
   using `(τ_O)_F = τ` gives `i_F ≫ f' = τ ≫ j_F`.

## Relation to the outline of the statement

The statement's Markdown outlines a route through Galois descent from a finite unramified
extension. The implemented proof works over the integers `A` of the maximal unramified
extension and descends along the fpqc cover `Spec A → Spec 𝒪[F]`. The descent obstruction
is a scheme-valued cocycle in the image of `T` in the adjoint quotient of `M`. Lang's
theorem in the form of `integralCocycleVanishing` kills it. This plays the role of the
vanishing of unramified Galois cohomology in the outline. As in the outline, the final
`f'` may differ from `f` by such a conjugation, which is trivial on `T_F`.

## Sources

- Brian Conrad, *Reductive group schemes* (2014), Theorem 6.1.17 (Isomorphism Theorem),
  through the Library's `affinePinnedIsomorphismTheorem`.
- Lang's theorem and fpqc descent through `integralCocycleVanishing` and the Library's
  descent of local isomorphisms. Their Markdown pages give their sources.
