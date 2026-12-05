# General-linear derivatives commute with determinant character twists

Module `Langlands.AllFieldBZ.Representation.Derivative.GeneralLinearDerivativeCharacterTwist`,
namespace `Langlands.AllFieldBZ.Derivative.CharacterTwist`.

Let `F : LocalFieldPackage` be a nonarchimedean local field of any characteristic with
topological data `T`, and let `η : Induction.SmoothCharacter ℂ F.Carrierˣ` be a smooth
character (a homomorphism `Fˣ →* ℂˣ` with open kernel). The module proves that every
Bernstein–Zelevinsky derivative `GL_N → GL_(N-k)` commutes, up to natural isomorphism, with
twisting by `η ∘ det`:

- `generalLinearDerivativeTwistIso T ψ η N k hk` is a natural isomorphism
  `twistFunctor (η ∘ det on GL_N) ⋙ generalLinearDerivative T ψ N k hk ≅
  generalLinearDerivative T ψ N k hk ⋙ twistFunctor (η ∘ det on GL_(N-k))`, for every
  nontrivial unitary additive character `ψ` and every `k ≤ N`.

In Bernstein–Zelevinsky's notation this says `(π ⊗ (η ∘ det))^{(k)} ≅ π^{(k)} ⊗ (η ∘ det)`.

## Definitions

- `determinantCharacter T η m : GeneralLinear m F →* ℂˣ` is `η ∘ det`, with open kernel
  `isOpen_ker_determinantCharacter`.
- `mirabolicCharacter T η n` is the restriction of `η ∘ det` on `GL_(n+1)` to the mirabolic
  subgroup `P_(n+1)`, with open kernel `isOpen_ker_mirabolicCharacter`.

## Proof

- `determinant_radical`: every element of the mirabolic radical has determinant one, so
  `radical_le_ker_mirabolicCharacter` holds.
- `mirabolicCharacter_levi` and `mirabolicCharacter_successor`: pulled back along the Levi
  embedding `GL_n ≃ leviSubgroup n ⊆ P_(n+1)` (`leviContinuousEquiv`), the mirabolic character
  is `η ∘ det` on `GL_n`; pulled back along the successor embedding
  `P_(n+1) ≃ successorSubgroup n ⊆ P_(n+2)` (`successorContinuousEquiv`), the rank `n + 1`
  mirabolic character is the rank `n` one. Both follow from the determinant identities
  `Langlands.Derivative.JacquetNormalization.determinant_levi` and `determinant_successor`.
- `psiMinusUnnormalizedTwistIso` and `phiMinusUnnormalizedTwistIso`: the unnormalized `Ψ⁻` and
  `Φ⁻` are Jacquet localizations at a character of the radical followed by pullback along the
  Levi or successor equivalence. The field-independent lemma
  `Langlands.Derivative.DeterminantTwist.localizationPullbackTwistIso` (module
  `Langlands.Representation.Derivative.GeneralLinearDerivativeDeterminantTwistProof`) turns the
  three facts above into a natural isomorphism.
- `psiMinusTwistIso`, `phiMinusTwistIso`: the normalized functors differ from the unnormalized
  ones by a twist, and twists commute (`twistCommIso`).
- `phiMinusIterateTwistIso` (induction on the number of `Φ⁻`), `mirabolicDerivativeTwistIso`,
  `generalLinearRestrictionTwistIso`, `generalLinearDerivativePositiveTwistIso` and
  `generalLinearRankCastTwistIso` paste these isomorphisms (`pasteIso`) along the definition of
  `generalLinearDerivative` in `Langlands.AllFieldBZ.Representation.Derivative.Iteration`.
- `generalLinearDerivativeTwistIso` is the identity isomorphism for `k = 0` and the pasted
  isomorphism for `k + 1`.

The route is the proof of the p-adic `Langlands.Derivative.generalLinearDerivativeDeterminantTwist`
with `|det|^s` replaced by `η ∘ det` and the p-adic package replaced by the all-field package;
the field-independent steps are imported from that proof module rather than repeated.

## Relation to the literature

This is a derived specialization of Bernstein and Zelevinsky, *Induced representations of
reductive p-adic groups I* (1977), registered as `bernstein-zelevinsky-1977-induced-i`, by the
same argument as the p-adic page
`Langlands/Representation/Derivative/GeneralLinearDerivativeDeterminantTwistProof.md`, which
gives the page references: Proposition 1.9(f), printed p.445, states that for a character `χ`
of `G`, `χ ∘ r_{U,θ} = r_{U,χθ} ∘ χ`; here `χ = η ∘ det` is trivial on the radicals, so
`χθ = θ`. The functors `Ψ⁻`, `Φ⁻` are those of §§3.1–3.2 and the derivative is that of §3.5
and §4.3. Nothing in these steps uses the characteristic of `F`. The Lean route above is the
proof; the citation supplies no step of it.
