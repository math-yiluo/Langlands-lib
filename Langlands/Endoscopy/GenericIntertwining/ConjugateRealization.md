# Same-Levi integrals under conjugation by a Weyl lift

Let `x : Lift D E` be a Weyl lift with representative `x̃ = x.rep`, and let `x` carry the
parabolic decompositions `Q, Q'` with Levi factor `D.M` onto `Q₁, Q₁'` with Levi factor `E.M`
(`h : x.Transports Q Q₁`, `h' : x.Transports Q' Q₁'`). The module proves that conjugation by
`x̃` carries a realization of the same-Levi integral for `(Q, Q', π, μ)` to one for
`(Q₁, Q₁', x π, μ₁)`, when the measures correspond under `y ↦ x̃ y x̃⁻¹`.

- `LeviParabolic.Realizes.conj h h' hμ hJ hJJ` assumes that the σ-algebras on
  `WeylQuotient Q.N Q'.N 1 = (N_Q ∩ N_{Q'}) \ N_{Q'}` and
  `WeylQuotient Q₁.N Q₁'.N 1` equal their respective Borel σ-algebras (`BorelSpace`).
  The hypothesis `hμ` says that `∫⁻ Φ dμ = ∫⁻ Φ' dμ₁` for all `Φ`, `Φ'` with values in `[0, ∞]` such that
  `Φ(N y) = Φ'(N₁ y')` whenever `y' = x̃ y x̃⁻¹`. If `J : I_Q(π) → I_{Q'}(π)` is given by the
  same-Levi integral for `μ` (`LeviParabolic.Realizes`) and
  `J₁ : I_{Q₁}(x π) → I_{Q₁'}(x π)` satisfies `L(x̃) ∘ J = J₁ ∘ L(x̃)`, where
  `L(x̃) f (g) = f (x̃⁻¹ g)` (`Lift.Transports.left` with scalar `1`), then `J₁` is given by
  the same-Levi integral for `μ₁`.

## Source

J. Arthur, *The endoscopic classification of representations: orthogonal and symplectic
groups*, AMS Colloquium Publications 61 (2013), §2.3, pp. 79–83, gives the same-Levi
integral and the quotient measures. Here the change of variables `y ↦ x̃ y x̃⁻¹` in that
integral applies to Weyl representatives that transport the specified quotient measures.
This condition accounts for the Jacobian of the change of variables.

## Auxiliary result

- `Homeomorph.measurePreserving_of_lintegral_indicator` (in the namespace
  `Langlands.Endoscopy.GenericIntertwining`): a homeomorphism `T : Y ≃ₜ X` of Borel spaces is
  measure preserving from `ν` to `μ` if, for every measurable `A ⊆ X`, the indicator of `A`
  has the same integral for `μ` as the indicator of `T⁻¹ A` for `ν`. Indeed
  `(T_* ν)(A) = ν(T⁻¹ A)`, and both sides are integrals of indicators
  (`lintegral_indicator_one`).

## Proof of `LeviParabolic.Realizes.conj`

Conjugation by `x̃⁻¹` restricts to a topological isomorphism `e⁻¹ : N_{Q₁'} → N_{Q'}`
(`subgroupEquiv` of `Continuous.innerConjugationEquiv x̃`, using `h'.radical`), and it carries
`N_{Q₁} ∩ N_{Q₁'}` onto `N_Q ∩ N_{Q'}` (by `h.radical`). Hence it descends to a homeomorphism
`T : (N_{Q₁} ∩ N_{Q₁'}) \ N_{Q₁'} ≃ₜ (N_Q ∩ N_{Q'}) \ N_{Q'}`,
`T(N₁ y') = N(x̃⁻¹ y' x̃)` (`QuotientIntegration.leftQuotientHomeomorphOfOpenHom`). Applied to
indicators, `hμ` shows that `T` carries `μ₁` to `μ`
(`Homeomorph.measurePreserving_of_lintegral_indicator`): for `y' = x̃ y x̃⁻¹` one has
`x̃⁻¹ y' x̃ = y`, so `1_A(N y) = 1_A(T(N₁ y'))`.

Let `f₁` be a section of `I_{Q₁}(x π)` and `g ∈ G`. Put `f = L(x̃)⁻¹ f₁`, so that
`f(y) = f₁(x̃ y)` (`Lift.Transports.conjugator_left_symm_eval`) and `L(x̃) f = f₁`. The
realization of `J` at the section `f` and the point `x̃⁻¹ g` gives a function `Φ` on
`(N_Q ∩ N_{Q'}) \ N_{Q'}` with `Φ(N y) = f(y x̃⁻¹ g)` and whose integrals against the
smooth functionals represent `(J f)(x̃⁻¹ g)`. Then `Φ ∘ T` satisfies
`(Φ ∘ T)(N₁ y') = f(x̃⁻¹ y' x̃ x̃⁻¹ g) = f₁(y' g)`, as the realization of `J₁` requires. By
`L(x̃) ∘ J = J₁ ∘ L(x̃)`, `(J₁ f₁)(g) = (L(x̃)(J f))(g) = (J f)(x̃⁻¹ g)`. Finally the
integral identity is transported along `T`, which is measure preserving, and along the
isomorphism `x.levi⁻¹ : E.M → D.M` of the representations (`hasIntegral_comp_equiv`).
