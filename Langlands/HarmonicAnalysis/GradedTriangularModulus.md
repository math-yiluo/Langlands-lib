# Haar modulus through graded triangular coordinates

The module `Langlands.HarmonicAnalysis.GradedTriangularModulus` computes Haar moduli
`mulEquivHaarChar` and `addEquivAddHaarChar` through coordinates. Its main use is
the modulus of conjugation on a unipotent group, computed through the group's Lie algebra in
`Langlands.BaseChange.Unitary.SimilitudeRadicalModulus`.

## Results

**Triangular coordinates** (`mulEquivHaarChar_eq_addEquivAddHaarChar_of_triangular`).
Let `H` be a locally compact group and `V` a second countable locally compact additive
group, both with Borel σ-algebras. Let `Φ : H ≃ₜ V` be a homeomorphism, which need not be
a homomorphism. Let `e : V ≃ₜ+ ∀ i, X i` be a grading of `V` by a finite family of second
countable locally compact additive groups, and `rank : ι → ℕ` a rank on its indices.
Assume that left translations of `H` are triangular in these coordinates. That is, for
every `g ∈ H` and index `i`, the change `e (Φ (g Φ⁻¹ v)) i - e v i` of the `i`-th
component depends only on the components of `v` of smaller rank. Let `ψ` be a
topological automorphism of `H` and `A` an additive one of `V` with `Φ ∘ ψ = A ∘ Φ`.
Then `mulEquivHaarChar ψ = addEquivAddHaarChar A`.

**Coordinatewise automorphisms** (`addEquivAddHaarChar_eq_prod_of_coordinates`). Let
`e : (∀ i, X i) ≃ₜ+ V` be a topological additive isomorphism over a finite index type, and let
`a` act on `V` as the family `b i` acts on the coordinates:
`a (e x) = e (fun i => b i (x i))`. Then `addEquivAddHaarChar a = ∏ i, addEquivAddHaarChar (b i)`.

**Two factors** (`addEquivAddHaarChar_eq_mul_of_prod`). The same holds for
`e : X₁ × X₂ ≃ₜ+ V` and `a (e x) = e (b₁ x.1, b₂ x.2)`:
`addEquivAddHaarChar a = addEquivAddHaarChar b₁ * addEquivAddHaarChar b₂`. Here
`X₂` and `V` are second countable.

**Transport** (`addEquivAddHaarChar_eq_of_transport`). If `e : X₁ ≃ₜ+ V` and
`a (e x) = e (b x)`, then `addEquivAddHaarChar a = addEquivAddHaarChar b`.

## Proofs

*Triangular coordinates.* Let `π` be the product of additive Haar measures on
`∀ i, X i`, and `λ = e⁻¹_* π`, an additive Haar measure on `V`. In the coordinates `e`,
the left translation by `g` has the form `x ↦ x + f(x)`, where the `i`-th component of
`f` depends only on components of smaller rank. By `finiteTriangularTranslation`
(module `Langlands.HarmonicAnalysis.TriangularTranslationProof`), such a map preserves
`π`. So every left translation of `H` preserves `λ` transported to `H`, and
`μ = (Φ⁻¹)_* λ` is left invariant. It is finite on compacts and positive on open sets,
since `Φ` is a homeomorphism, so `μ` is a Haar measure. It is regular because `H` is
second countable, being homeomorphic to `V`. By `mulEquivHaarChar_eq_of_smul_map`, it
suffices to show `addEquivAddHaarChar A • ψ_* μ = μ`. This follows by transporting
`addEquivAddHaarChar_smul_map` for `λ` along `Φ ∘ ψ = A ∘ Φ`.

*Coordinates, two factors, transport.* The additive Haar measure `e_* π` on `V` is
regular, being an additive Haar measure on a second countable locally compact group. In
each case the lemma `addEquivAddHaarChar_eq_of_smul_map` reduces the claim to a scaling
identity for the image of a product measure. For coordinates,
`Measure.pi_map_pi` and `pi_nnreal_smul` give
`(∏ i, addEquivAddHaarChar (b i)) • (∏ i, b i)_* ν_i = ∏ i, ν_i`. For two factors,
`Measure.map_prod_map`, `Measure.prod_smul_left` and `Measure.prod_smul_right` give the
analogous identity. Transport uses the single factor `b`.

## Provenance

The modulus of an automorphism of a locally compact group is that of Weil, *L'intégration
dans les groupes topologiques et ses applications* (1940), and of Bourbaki, *Intégration*,
Ch. VII, §1, no. 4. The first result is a coordinate form of the familiar computation of
the modulus of a unipotent group through its Lie algebra. It applies to a non-additive
homeomorphism, such as a Cayley transform, provided left translations are triangular.
