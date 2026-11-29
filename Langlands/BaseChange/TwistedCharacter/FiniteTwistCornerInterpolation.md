# Interpolation of twisted traces in a compact open corner

## Statement

`finiteTwistCornerInterpolation` works on a Hausdorff, locally compact, totally
disconnected topological group `G` with its Borel σ-algebra and a Haar measure
`μ`. It also fixes an automorphism `θ` of `G` and a compact open subgroup `K`
with `θ⁻¹(K) ⊆ K`. The degree data are a locally constant homomorphism
`p : G → L` to a commutative group with `p ∘ θ = p` and `K ⊆ ker p`, and a
homomorphism `c : Z → center(G)` from a commutative group. The hypotheses ask
that `p ∘ c` be injective, that its image have finite index in `L`, and that
the characters `L → ℂˣ` separate the points of `L`
(`twistParameterEvaluation` is injective).

The input is a finite family of irreducible admissible representations `π i`,
each with a nonzero `K`-fixed space and an isomorphism `A i : π i ≅ π i ∘ θ`.
Write `d i` for the twisted distribution of `(π i, A i)` and `D[χ]` for the
twist of a distribution by the character `χ ∘ p`. Two more hypotheses are
needed. Left translation of tests by `c a` multiplies `d i` by a character
value `ω i a`. A complex linear functional `Φ` on distributions satisfies
`Φ (D[χ] (d i)) = finsuppCharacterSum (coeff i) χ` for finitely supported
`coeff i : L →₀ ℂ`. The theorem then gives one `K`-bi-invariant test `f` with
`D[χ] (d i) f = Φ (D[χ] (d i))` for every `i` and every character `χ` of `L`.

## Proof

*Finite families in the corner.* The private lemma
`exists_corner_test_on_finite_family` takes a finite family of visible
irreducible pairs and a functional `Φ`. It chooses one representative for
each isomorphism class of the underlying representations. The Library theorem
`exists_twistedDistribution_corner_values` supplies a corner test with the
prescribed values `Φ (d q)` on these pairwise inequivalent representatives.
For a pair whose representation is isomorphic to a representative's,
`exists_twistedDistribution_eq_smul_of_equiv` makes its twisted distribution
a scalar multiple of the representative's. The equality therefore carries
over by linearity.

*The corner projection.* `cornerProject` sends a test `f` to `e_K * f * e_K`,
where `e_K` is the normalized indicator of `K`. This is the projection
`HeckeAlgebra.Corner.project` read as a `K`-bi-invariant test, and it fixes
tests already in the corner (`cornerProject_corner`). Multiplication by a
character trivial on `K` fixes `e_K` and is multiplicative for convolution, so
it commutes with the projection (`cornerProject_characterMultiplyTest`).
Translation by a central element is both a left and a right translation, and
it also commutes with the projection (`cornerProject_leftTests`).

*Transport of the functional.* Let `r` be the projection, viewed as an
endomorphism of the Schwartz–Bruhat space. Take the family `t (i, χ) = D[χ] (d i)`.
The characters `χ ∘ p` are trivial on `K`, so twisting preserves the nonzero
`K`-fixed spaces (`fixedVectors_twist_eq_of_le_ker`). By
`twistedDistribution_twist_eq_comp`, each `t (i, χ)` is the twisted
distribution of the twisted pair built by `twistTwistedIntertwiner`. Applying the
finite-family lemma to evaluation at a test `f` gives the following: for each
finite set of indices, some test fixed by `r` takes the same values as `f`
under those `t j`. The lemma `exists_functional_on_projected_duals` deduces that `λ ↦ λ ∘ r`
is injective on the span of the `t j`. Composing `Φ` with a linear left inverse
gives a functional `Ψ` with `Ψ (t j ∘ r) = Φ (t j)` for all `j`.

*Interpolation of the projected family.* Put `d' i = d i ∘ r`. Since `r`
commutes with character multiplication, `(D[χ] (d i)) ∘ r = D[χ] (d' i)`, so
`Ψ` has the same finite character expansions on the twists of `d' i`.
Since `r` commutes with central translations, `d' i` keeps the central
characters `ω i`. The private lemma
`finiteTwistFamilyInterpolation_of_centralCharacters` then gives a test `f`
with `D[χ] (d' i) f = Ψ (D[χ] (d' i))`. It extends each `ω i⁻¹` along the
injective map `p ∘ c` to a character `η i` of `L` by
`Topology.exists_complex_character_extension`. Twisting by `η i` makes the
distributions invariant under translation by the image of `c`, and it
multiplies each expansion coefficient at `l` by `η i l`. Finally
`finiteTwistFamilyInterpolation` applies to the normalized family, and
twisting back by `η i⁻¹` returns the original one. The corner test `r f` then satisfies
`D[χ] (d i) (r f) = D[χ] (d' i) f = Ψ (D[χ] (d i) ∘ r) = Φ (D[χ] (d i))`.

## Provenance

This is a fixed-level form of the interpolation on finitely many unramified
twist orbits in Bernstein–Deligne–Kazhdan, *Trace Paley-Wiener theorem for
reductive p-adic groups*, J. Analyse Math. 47 (1986), §4.2, printed
pp. 184–185. Rogawski, *Trace Paley–Wiener theorem in the twisted case*,
Trans. Amer. Math. Soc. 309 (1988), refers to that argument for twisted
traces in the proof of Proposition 11.2, printed p. 229. The Lean argument
above has its own route to a test in the `K`-bi-invariant corner: it
transports the functional through the corner projection.
