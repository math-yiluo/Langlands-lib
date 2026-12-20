# Source inputs of the first derivative witness

Source: H. Atobe, W. T. Gan, A. Ichino, T. Kaletha, A. Mínguez, S. W. Shin,
*Local intertwining relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3. The module uses Lemma C.2.3 (Aubert duality and derivatives) and
Theorem C.1.3 (Casselman's criterion, after Konno, Lemma 2.4), as they enter the proof of
Lemma 7.2.3 (p. 125).

## Role

The proof of Lemma 7.2.3 starts from an irreducible representation `π₀` of a classical group
`G₀` that is not almost supercuspidal. It passes to the Aubert dual `σ = π̂₀`, a tempered
representation, and uses two facts about Jacquet modules of the actual group `G₀`:

1. Aubert duality reverses exponents. Lemma C.2.3 states that
   `(D_ρ(π))^ = D_{ᶜρ^∨}(π̂)` for every irreducible cuspidal `ρ` of `GL_d(E)` and every
   finite-length `π`. If `ρ = ρ₀ ⊗ |det|^s` with `ρ₀` unitary, then
   `ᶜρ^∨ = ᶜρ₀^∨ ⊗ |det|^{-s}` with `ᶜρ₀^∨` again unitary. So the exponent `s` of `π` appears
   as the exponent `-s` of `π̂`.
2. Casselman's criterion. Let `σ` be tempered and let `τ ⊗ σ₀` be a constituent of a Jacquet
   module along a maximal parabolic. Then the central character `χ_u |·|^t` of `τ` has
   `t ≥ 0`. For `τ = ρ₀ ⊗ |det|^s` on `GL_k(E)`, `k > 0`, the exponent is `t = k s`, so `s ≥ 0`.

The module `Langlands.Endoscopy.CoTempered.FirstDerivative` states the representation theory
relative to a supplied system of maximal parabolics `C : ClassicalParabolics E G` with chosen
Levi identifications `GL_k(E) × H`. It does not construct the Aubert involution of `G`. This
module therefore states the two facts as named propositions about `C`, the local field data
`T` and the representations involved. They are the source hypotheses that a statement of the
first derivative witness takes for the given `C`, `π₀` and its tempered dual.

## Definitions

Write `Occ(π, s)` for `C.OccursTwist T π (fun _ _ => True) s`. It means: along some maximal
proper parabolic `P ∈ C`, with Levi `GL_k(E) × H`, some `ρ ⊗ τ` occurs in the normalized
Jacquet module of `π` (as a quotient of a subrepresentation, with `ρ ⊠ τ` irreducible on the
Levi). Here `ρ ≅ ρ₀ ⊗ |det|_E^s` for some irreducible, supercuspidal, unitarizable `ρ₀`. The
absolute value is the normalized one of `T`.

- `ClassicalParabolics.AubertExponentReflection C T π π'`: for every real `s`,
  `Occ(π, s)` implies `Occ(π', -s)`. For `π' = π̂` this is the consequence of Lemma C.2.3
  in item 1. The supercuspidal `ᶜρ₀^∨` is not recorded, because the predicate in `Occ` is
  `True`.
- `ClassicalParabolics.CasselmanNonnegative C T σ`: for every real `s`, `Occ(σ, s)` implies
  `0 ≤ s`. For tempered `σ` this is the supercuspidal case of Theorem C.1.3 in item 2.

In `FirstWitnessRealization`, the fields `aubert` and `casselman` are exactly
`AubertExponentReflection C T X.D.π₀ rep` and `CasselmanNonnegative C T rep` after unfolding.
