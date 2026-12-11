# Finitely many Verma parameters with a given central character

The module `Langlands.Algebra.HarishChandra.VermaCentralFibre` proves that, given the
Harish-Chandra isomorphism, a character of the centre `Z(𝔤)` of `U(𝔤)` is the central character
of only finitely many mirror Verma right ideals.

## Statement

`finite_vermaCentralFibre`: let `𝔤` be a finite-dimensional complex Lie algebra, `𝔥` a split
Cartan subalgebra (`IsSplitCartan H`), `B` a weight basis with half-sum `B.rho Y` of the roots
with positive real part at a real-regular `Y ∈ 𝔥`. Suppose given

- an algebra isomorphism `hc : Z(𝔤) ≃ S(𝔥)^W` onto the reflection-invariant polynomials
  `reflectionInvariantSubalgebra H`, normalized as in `HarishChandraIsomorphismStatement`:
  `z - Λ(hc z) ∈ R_Y(Λ + ρ)` for all `Λ ∈ 𝔥^*` and central `z`, where `R_Y(λ) = vermaIdeal H Y λ`
  is the mirror Verma right ideal of the module `SplitCartanVerma`;
- the finiteness of the root reflection group `W = rootReflectionGroup H`;
- the orbit property: two linear forms `Λ, Λ'` on `𝔥` with the same values on every
  reflection-invariant polynomial satisfy `s Λ = Λ'` for some `s ∈ W`.

Then for every algebra character `χ` of `Z(𝔤)` the set of `λ ∈ 𝔥^*` with
`z - χ(z) ∈ R_Y(λ)` for all central `z` is finite.

## Proof

If the set is empty there is nothing to prove; otherwise fix one of its elements `λ₀`. For `λ`
in the set and an invariant polynomial `q`, apply the normalization of `hc` to `Λ = λ - ρ` and
the central element `hc⁻¹(q)`: both `Λ(q)` and `χ(hc⁻¹ q)` are scalars congruent to `hc⁻¹(q)`
modulo `R_Y(λ)`, so they are equal by the uniqueness `eq_of_sub_mem_vermaIdeal`. Hence
`λ - ρ` and `λ₀ - ρ` agree on every invariant polynomial, the orbit property gives `s ∈ W` with
`λ = s(λ₀ - ρ) + ρ`, and the set lies in the image of the finite group `W`.

This is the finiteness used in the proof of Wallach, *Real Reductive Groups I* (1988),
Lemma 4.1.3 (printed pp. 109–110): for a central character `χ`, the set
`S = {Λ ∈ 𝔥^* | χ_Λ = χ}` of Harish-Chandra parameters is finite, by Theorem 3.2.4 (printed
p. 79), and the highest weight `μ` of a highest weight vector in a subquotient with central
character `χ` satisfies `μ + ρ ∈ S`. Here the Harish-Chandra isomorphism, the finiteness of `W`
and the orbit property are hypotheses of the theorem.
