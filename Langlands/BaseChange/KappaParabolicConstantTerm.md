# The `κ`-weighted normalized parabolic constant term

Module `Langlands.BaseChange.KappaParabolicConstantTerm`. For a nonarchimedean local field `E`,
a block shape `B` of `n` and a continuous character `κ : Eˣ → Circle`, it constructs the
complex-linear map

`kappaParabolicConstantTerm E B κ hκ : SchwartzBruhat (GL_n(E)) →ₗ[ℂ] SchwartzBruhat (B.Levi E)`,

`φ ↦ (x ↦ δ_P(x)^{1/2} ∫_U ∫_K κ(det k) φ(k⁻¹ x u k) dk du)`,

where `K = GL_n(𝒪_E)` carries its Haar probability measure `standardCompactHaar E n`, the block
upper unipotent radical `U` carries the Haar measure `standardRadicalHaar E B` giving `U ∩ K`
volume one, and `δ_P^{1/2}` is `(LocalFieldData.ofInstances E).leviHalfModulus B`.

## Origin

This is the function `ψ` of the `κ`-twisted van Dijk formula (`KappaVanDijkStatement`), the
constant term along the standard parabolic subgroup `P = M U` weighted by `κ ∘ det` on `K`. Its
unweighted form is Henniart–Lemaire, *Changement de base et induction automorphe pour GL_n en
caractéristique non nulle*, Mém. SMF 124 (2011), II.4.5, printed p. 86, at `σ = 1`
(`φ_P(m) = δ_P(m)^{1/2} ∫_{U × K} φ(k⁻¹ m u k) du dk`). The weight comes from the operator
`A(f)(g) = κ(det g) A_M(f(g))` of the induced representation (`inducedKappaIntertwiner`) when the
trace of `i(π)(φ) ∘ A` is computed on `K`: the factor `κ(det k)` is what remains of `κ(det g)` on
the compact coordinate in the Iwasawa decomposition `G = M U K`.

## Construction

- `kappaConjugationKernel E κ hκ φ` is the Schwartz–Bruhat function `(g, k) ↦ κ(det k) φ(k⁻¹ g k)`
  on `G × K`: the Library's `twistedConjugationKernel` for the identity automorphism, multiplied by
  the locally constant weight `(g, k) ↦ κ(det k)` (`isLocallyConstant_kappaCompactWeight`, from
  `isLocallyConstant_circleCharacter`).
- `kappaCompactAverage E κ hκ μK` integrates the kernel over `K` (`SchwartzBruhat.partialIntegral`);
  it is linear because the integrands are integrable (`integrable_kappaCompactFibre`).
- `kappaParabolicConstantTerm` composes the compact average with the Library's
  `radicalIntegral B (standardRadicalHaar E B)` (restriction to `M U` and integration over `U`) and
  multiplication by `δ_P^{1/2}`, which is locally constant (`isLocallyConstant_leviHalfModulus`).

## Evaluation

- `kappaParabolicConstantTerm_apply` gives the value at `x` with the standard measures, the
  radical point read in the parabolic subgroup.
- `kappaParabolicConstantTerm_apply_unipotentSubgroup` gives the value for any Haar measure `μU`
  on the ambient radical `B.unipotentSubgroup E` with `μU(U ∩ K) = 1` and any Haar probability
  measure `μK` on `K`:
  `δ_P(x)^{1/2} ∫_U ∫_K φ(k⁻¹ x u k) κ(det k) dμK dμU`, the form in which `KappaVanDijkStatement`
  states its hypothesis on `ψ`. The proof transports `μU` along `unipotentAmbientEquivContinuous`
  and identifies both measures with the standard ones by `eq_standardCompactHaar` and
  `eq_standardRadicalHaar`.
