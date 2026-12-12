# Central characters of unitary representations of `GL_n(ℂ)`

Module: `Langlands.Representation.RealReductive.ComplexGroupCentralCharacter`, namespace
`Langlands.RealReductive.ComplexGroupGK`.

`HasInfinitesimalCharacterOfWeight π wt` says that the centre of
`U(𝔤𝔩_n(ℂ) × 𝔤𝔩_n(ℂ))` acts through `π` by the scalars by which it acts on a
finite-dimensional irreducible representation with a highest weight vector of weight `wt`.

## Definitions

* `factorIndex b`: the factor `0` or `1` of `Fin 2` for `b = false` or `true`.
* `blockHom b`: the inclusion `X ↦ (X in the factor b)` of `𝔤𝔩_n(ℂ)` into
  `𝔤𝔩_n(ℂ) × 𝔤𝔩_n(ℂ)` (`blockHom_apply`). It is `lieEquiv` composed with the Library's
  `ComplexStandardCentralCharacter.blockLie`.
* `envEquiv`: the map `U(ℂ ⊗_ℝ 𝔤𝔩_n(ℂ)) → U(𝔤𝔩_n(ℂ) × 𝔤𝔩_n(ℂ))` induced by `lieEquiv`. It maps
  central elements to central elements (`envEquiv_mem_center`).
* `centralElement b z`, for `z` in the centre `Z(𝔤𝔩_n(ℂ))` of `U(𝔤𝔩_n(ℂ))`: the image of
  `blockEnveloping n (factorIndex b) z`, a central element.
* `casimirValue μ = ∑_p μ_p² + ∑_{p<q} (μ_p - μ_q)`.

## Results

* `lift_centralElement`: `π` applied to `centralElement b z` is the action of `z` through
  `π ∘ blockHom b`.
* `lift_blockHom_hw`, `isHighestWeightVector_blockHom`: a highest weight vector of weight `wt`
  for `𝔤𝔩_n(ℂ) × 𝔤𝔩_n(ℂ)` is a highest weight vector of weight `wt b` for each factor. The
  central elements of the factor act on it by the Library's upper highest-weight character
  `VermaShifted.upperCharacter n (wt b)`.
* `lift_centralElement_of_hasInfinitesimalCharacterOfWeight`: under
  `HasInfinitesimalCharacterOfWeight π wt`, `centralElement b z` acts through `π` by
  `upperCharacter n (wt b) z`. Compare with the finite-dimensional witness on its highest
  weight vector.
* `factorCasimir_eq`: under the same hypothesis, the Casimir operator of the factor `b` satisfies
  `factorCasimir π b = casimirValue (wt b) • 1`. The Casimir element is Gelfand's
  `VermaCentral.gel n 2`, of the shape computed by `lift_gel_two`. Its value comes from
  `DiracGL.casimir_hw` on the highest weight vector of the witness.
* `perm_blockExponent`: let `A` be a nonzero map from the `U(n)`-finite functions of the standard
  module of `ds` to the `U(n)`-finite vectors of `P` that intertwines `complexStandardLie` and
  `gkLie P`. Under `HasInfinitesimalCharacterOfWeight P.lie wt`, the list of `t_d + l_d/2`
  (for `b = false`), or of `t_d - l_d/2` (for `b = true`), over the characters `d` of `ds` is a
  rearrangement of `(wt b i + ρ_i)_i`. Here `t` is the exponent and `l` the weight.
  * Proof: `ComplexStandardCentralCharacter.envelopingAction_blockEnveloping` computes the block
    centre on the standard module; `envelopingAction_intertwine` transports it through `A`.
  * The two upper characters agree, so `VermaShifted.upperCharacter_eq_iff` gives the
    rearrangement.

## Provenance

The infinitesimal character of a principal series of `GL_n(ℂ)` is given by the Library's
`ComplexStandardCentralCharacter`; Harish-Chandra's theorem in the form of
`upperCharacter_eq_iff`; Gelfand's central elements by `VermaCentral.gel`. The combination is
derived.
