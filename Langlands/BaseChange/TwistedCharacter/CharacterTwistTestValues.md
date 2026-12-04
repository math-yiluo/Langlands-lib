# Test values of twisted characters for character twists

The module `Langlands.BaseChange.TwistedCharacter.CharacterTwistTestValues` proves that the
twisted distributions `φ ↦ tr(ρᵢ(φ) ∘ Tᵢ)` of finitely many pairwise inequivalent irreducible
admissible representations `ρᵢ`, twisted by endomorphisms `Tᵢ` that intertwine `ρᵢ` with its
twist by a character, take every prescribed family of values on one test function. Hence
these distributions are linearly independent. For `G = GL_n(F)` and the character
`g ↦ κ(det g)` the endomorphisms are the `κ`-intertwiners of the Library's
`IsKappaIntertwiner` (module `Langlands.BaseChange.KappaLift`).

The twisted distribution is the Library's `twistedDistribution μ ρ hρ T` (module
`Langlands.BaseChange.TwistedCharacter.Basic`): the finite-rank trace of `ρ(φ) ∘ T`.

## Provenance

The module `Langlands.BaseChange.TwistedCharacter.LinearIndependence` proves the same results
for endomorphisms with `T ∘ ρ(g) = ρ(θ g) ∘ T` for a group automorphism `θ`, by the
Hecke-corner argument of Arthur–Clozel, *Simple Algebras, Base Change, and the Advanced Theory
of the Trace Formula* (1989), Chapter 1, Lemma 6.3. That argument uses the twisting relation
only to show that `T` maps the fixed vectors of a suitable compact open subgroup `K` into
themselves. Here the relation is `ρ(g) ∘ T = χ(g) · (T ∘ ρ(g))` for a function `χ : G → ℂ` with
nonzero values, which is not of the form `ρ(θ g)` for an automorphism `θ`. The fixed-vector
property is obtained from smoothness instead (see `character_eq_one_of_fixes`). The theorem
`exists_twistedDistribution_corner_values_of_preserves` repeats the corner argument of
`exists_twistedDistribution_corner_values` with that property as its hypothesis.

For `χ = κ ∘ det` the linear independence is the distribution form of the linear independence
of `κ`-twisted characters on the regular set in Henniart–Herb, *Automorphic induction for GL(n)
(over local non-archimedean fields)*, Duke Math. J. 78 (1995), 3.9, Corollary (ii), printed
p. 143 (source ID `henniart-herb-1995-induction`). That corollary is stated for functions on the
regular set and derived from the Theorem of 3.9 for `G⁰ = ker(κ ∘ det)`, whose proof on the same
page cites Harish-Chandra's work when `F` has characteristic zero and, in positive
characteristic, refers to an adaptation of Rodier's argument for `GL_n` to `G⁰`. The proof here
is different: it works with the distributions directly, by the Hecke-corner argument above, uses
no character functions and needs no assumption on the characteristic.

## Declarations

### `Langlands.BaseChange.exists_twistedDistribution_corner_values_of_preserves`

Let `G` be a Hausdorff, locally compact, totally disconnected topological group with its
Borel σ-algebra and a Haar measure `μ`, and `K` a compact open subgroup. Let `ρ i`, for `i` in a
finite type, be pairwise inequivalent irreducible admissible representations on complex vector
spaces `V i` (all in one universe), each with a nonzero `K`-fixed vector, and `T i` injective
endomorphisms of `V i` that map the `K`-fixed vectors of `ρ i` into themselves. For every
family `c i` of complex numbers there is an element `e` of the Hecke corner
`Hecke.HeckeAlgebra.Corner μ K hK` whose test function has twisted trace `c i` in
`(ρ i, T i)` for every `i`.

Proof: as for `exists_twistedDistribution_corner_values`. The spaces `M i` of `K`-fixed vectors
are finite-dimensional, simple and pairwise non-isomorphic modules over the corner
(`CompactCoefficientClass.isSimpleModule_fixedVectors`,
`Hecke.nonempty_equiv_of_cornerAction_eq_zero_iff`); `T i` restricts to an injective, hence
bijective, endomorphism `B i` of `M i`. For each `j`, `FiniteSimpleTrace.exists_action_projection`
gives `r` acting as the identity on `M j` and as zero on the other `M i`, and Burnside's theorem
(`RankOneGraded.exists_forall_eq_smul_of_isSimpleModule`) gives `s` acting on `M j` as `B j⁻¹`.
By the corner trace formula `twistedDistribution_corner_of_preserves_fixedVectors`, the element
`(dim M j)⁻¹ · r s` has twisted traces `1` at `j` and `0` elsewhere; the combination
`∑ j, c j • e j` has the prescribed values.

### `Langlands.BaseChange.injective_of_character_twisted`

For a group `G`, an irreducible representation `ρ` on `V`, a function `χ : G → ℂ` with nonzero
values and a nonzero endomorphism `T` with `ρ(g) ∘ T = χ(g) · (T ∘ ρ(g))` for all `g`, `T` is
injective. Proof: `ker T` is a subrepresentation (if `T v = 0` then
`χ(g) T(ρ(g) v) = ρ(g)(T v) = 0`), and it is not everything since `T ≠ 0`.

### `Langlands.BaseChange.character_eq_one_of_fixes`

With `ρ(g) ∘ T = χ(g) · (T ∘ ρ(g))` and `T v ≠ 0`, every `k` with `ρ(k) v = v` and
`ρ(k)(T v) = T v` has `χ(k) = 1`: evaluating the relation at `v` gives `T v = χ(k) T v`.

### `Langlands.BaseChange.mem_fixedVectors_of_character_twisted`

With `ρ(g) ∘ T = χ(g) · (T ∘ ρ(g))` and `χ = 1` on a subgroup `H`, `T` maps the `H`-fixed
vectors into themselves: `ρ(k)(T w) = χ(k) T(ρ(k) w) = T w` for `k ∈ H`.

### `Langlands.BaseChange.exists_twistedDistribution_test_values_of_character`

Let `G` and `μ` be as above, `ρ i` (`i` in a finite type) pairwise inequivalent irreducible
admissible representations, `χ : G → ℂ` with nonzero values and `T i` nonzero endomorphisms with
`ρ i (g) ∘ T i = χ(g) · (T i ∘ ρ i (g))`. For every family `c i` there is a Schwartz–Bruhat
function `f` with `twistedDistribution μ (ρ i) (hρ i) (T i) f = c i` for all `i`.

Proof: for each `i` choose `v i` with `T i (v i) ≠ 0` and open subgroups fixing `v i` and
`T i (v i)` (smoothness). `Hecke.TestFunction.commonCompactOpenBiInvariance` gives a compact
open subgroup `K` inside all of them. By `character_eq_one_of_fixes`, `χ = 1` on `K`; so
`T i` preserves the `K`-fixed vectors (`mem_fixedVectors_of_character_twisted`), `v i` is a
nonzero `K`-fixed vector, and `T i` is injective (`injective_of_character_twisted`).
`exists_twistedDistribution_corner_values_of_preserves` gives a corner element, whose test
function is `f`.

### `Langlands.BaseChange.twistedDistribution_linearIndependent_of_character`

Under the same hypotheses the family `i ↦ twistedDistribution μ (ρ i) (hρ i) (T i)` is linearly
independent over `ℂ`: evaluating a linear relation at the test function with values `1` at `j`
and `0` elsewhere shows that the coefficient of `j` vanishes.
