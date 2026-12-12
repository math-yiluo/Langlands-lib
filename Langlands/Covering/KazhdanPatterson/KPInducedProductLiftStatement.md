# Lifting is compatible with products along block shapes

`KPInducedProductLiftStatement` states, for the full group `GL_r(F)`, Proposition 3.4 together
with Proposition 3.10 (1) of Zou, *Local metaplectic correspondence and applications*: if
genuine representations `π̃ᵢ` of the Kazhdan–Patterson covers `G̃_{rᵢ}` lift to representations
`ρᵢ` of `GL_{rᵢ}(F)`, then a product `(π̃₁ × ⋯ × π̃_k)_ω̃` lifts to the normalized product
`ρ₁ × ⋯ × ρ_k`, provided both products are irreducible. "Lifts" is the character relation
`IsKPCharacterLift` of the module `Langlands.Covering.KazhdanPatterson.KPCharacterLift`, and the
product on the cover is `IsKPInducedProduct` of the module
`Langlands.Covering.KazhdanPatterson.KPInducedProduct`.

This file states the result and does not prove it.

## The data

The setting is that of `KPTemperedClassificationStatement`, with one cover for each rank `s`:

- `F` is a nonarchimedean local field of characteristic zero; `n` is positive, `F` contains a
  primitive `n`-th root of unity (`hζ`) and `n` is nonzero in `F` (`hn`).
- `H` is the Hilbert symbol `KTheory.hilbertNormResiduePairing hζ` or its inverse,
  `K s = steinbergKPCocycle (hc s) (ψ s) n hn hA H 0` for coefficient maps `ψ s` that take the
  value `H⁻¹ x y` on every Steinberg defect, and `G s = (K s).pointwiseMul (determinantTwist H c)`
  is the factor set of the cover `G̃_s` of `GL_s(F)` with twist `c`. `D s` is local splitting
  data for the projection of `G s` and supplies the topology of `G̃_s`; `ε` is a faithful
  character of `μ_n(F)`.
- `B` is a block shape of `r` with at least one block; block `i` has size `B.size i`.
- `πt i` is a genuine smooth representation of `G̃_{B.size i}` (`KPGenuineSmoothRep`), and
  `ρ i` is a complex representation of `GL_{B.size i}(F)` on `V i`.
- `ω` is a character of the centre of `G̃_r`, and `P` a genuine smooth representation of `G̃_r`.
- `π` is a complex representation of `GL_r(F)` on `W`, and `T` is the topological local-field
  data of `F` (`LocalFieldData.ofInstances F`), through which `T.normalizedProductInduced B ρ` is
  the normalized parabolic induction of `ρ 0 ⊗ ⋯ ⊗ ρ (k-1)` from the standard upper block
  parabolic subgroup of type `B`.

## The assertion

Suppose

1. `πt i` lifts to `ρ i` for every block `i`
   (`IsKPCharacterLift hn (K (B.size i)) H c (D (B.size i)) ε`);
2. `IsKPInducedProduct hn hA K H c D ε B hB πt ω P`: `P` is the normalized parabolic induction
   of the metaplectic tensor product of the `πt i` with central character `ω`;
3. `π` is isomorphic to `T.normalizedProductInduced B ρ`;
4. `P` and `π` are irreducible.

Then `P` lifts to `π` (`IsKPCharacterLift hn (K r) H c (D r) ε`).

## Relation to the source

Zou's Proposition 3.4 says that the metaplectic tensor product `(π̃₁ ⊗̃ ⋯ ⊗̃ π̃_k)_ω̃`, for any
character `ω̃` of `Z(G̃_r)` compatible with the factors in the sense of (2.5), lifts to
`ρ₁ ⊗ ⋯ ⊗ ρ_k` on the Levi subgroup. Proposition 3.10 (1) says that normalized parabolic
induction preserves the character relation (3.2) "in the general sense", without irreducibility.
Together they give the relation (3.2) between the characters of `P` and of `π`.

`IsKPCharacterLift` asks for more than the character relation: both representations irreducible
and admissible, and `P` genuine. The statement therefore assumes `P` and `π` irreducible; the
irreducibility of the factors is part of hypothesis 1. Genuineness of `P` is part of its type.
Zou works throughout with irreducible admissible representations.

The relation `IsKPCharacterLift` at rank `s` carries the normalizing constant
`d_F(d_s) |n|_F^{s/2}` of the cover `G̃_s`; the constants of the factors and of the product are
related through Zou's Corollary 2.4, which the proof of Proposition 3.4 uses.

## Sources and provenance

- J. Zou, *Local metaplectic correspondence and applications*, Math. Z. 305 (2023), article 43,
  doi:10.1007/s00209-023-03368-6. Source `zou-2023-local-metaplectic-correspondence`:
  - §2.3, "Page 7 of 33": the compatibility condition (2.5); "Page 8 of 33": Corollary 2.4.
  - §3.1, "Page 9 of 33" and "Page 10 of 33": the relation (3.2) and Proposition 3.4.
  - §3.3, "Page 13 of 33": Proposition 3.10 (1) and its proof.
  - §3.5, "Page 19 of 33": the proof of Proposition 3.20, which combines Proposition 3.4 and
    Proposition 3.10 (1) in this way.
