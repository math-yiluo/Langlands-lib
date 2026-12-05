# Localized matching tests at a regular elliptic restriction of scalars

Let `F` be a nonarchimedean local field of characteristic zero and `E/F` a cyclic
extension of degree `d` with generator `σ`, carrying the `F`-module topology. Let `κ` be a
character of `F^×` with kernel the norm subgroup, `b` an `F`-basis of `E`,
`ι : H = GL_m(E) → G = GL_{md}(F)` restriction of scalars, and `Δ` the transfer factor
`inductionTransferFactor b κ σ e₀` with `e₀ ≠ 0` and `σ e₀ = (-1)^{m(d-1)} e₀`.

## Statement

`exists_localizedKappaMatchingTests`: let `γ ∈ H` have regular elliptic image `ι(γ)`.
Fix Haar measures `μ_G`, `μ_H`, an open neighbourhood `U` of `ι(γ)`, and an open
neighbourhood `U'_i` of `σ^i γ` for each `i < d`. Then there are Schwartz–Bruhat
functions `φ` on `G` and `f_i` on `H`, and a complex number `a ≠ 0`, with the
following properties.

- `φ` is supported in the regular semisimple set and in `U`. Each `f_i` is
  supported in `U'_i`, and `∑ f_i` is supported in the elements with regular
  semisimple image.
- `φ` and `∑ f_i` have matching `κ`-orbital integrals (`AreKappaMatching`).
- `∫ φ dμ_G = a` and `(∫ f_i dμ_H) · Δ(γ)* = a` for every `i`.

These are the hypotheses on test functions of
`IsKappaLift.ellipticCharacter_of_localTests`. The source is Henniart–Herb,
*Automorphic induction for GL(n) (over local non-archimedean fields)*, §3.11
(printed pp. 144–146). There the character identity on the regular elliptic set
is derived from the lift relation by the Weyl integration formula and the transfer
of regular test functions, with the Galois-conjugate classes in `H` listed as in
§§3.9–3.10. The conjugation boxes below implement a localized version of that
argument: the tests are concentrated near one elliptic element and its Galois
conjugates, so the Weyl integration formula reduces to the measure of a box.

## Construction

The tests are constant on conjugation boxes `Ad(K)(B) = {k⁻¹ s k}`. Here `K` is a
compact open subgroup and `B` is a compact open set of regular points of a torus
that meets each conjugacy class at most once.

1. *Neighbourhoods.* Let `T_G` be the centralizer of `ι(γ)` and `T_i` the centralizer
   of `σ^i γ`. `WeylTorus.exists_conjugationBox_neighbourhood` gives, at `ι(γ)` in
   `G` (for the character `κ ∘ det`) and at each `σ^i γ` in `H` (for the trivial
   character), a compact open subgroup and a class-separating torus neighbourhood
   with three properties. Its boxes lie in `U` or `U'_i`. Its discriminant weight
   is constant. Every open subset `B` has a box of measure
   `|D(t₀)| · μ(K)/τ(T ∩ K) · τ(B)`, where `τ` is the normalized Haar measure of the
   torus.
2. *A common torus set.* The topological group isomorphisms
   `e_i : T_i ≅ T_G, s ↦ C^{-i} ι(s) C^i` (`galoisTorusEquiv`) carry the
   neighbourhoods at `σ^i γ` into `T_G`. Intersect with the neighbourhood at `ι(γ)`,
   the regular elliptic points (`isOpen_regularElliptic`), and the points where the
   transfer factor of the restriction preimage equals `Δ(γ)`. The transfer factor is
   locally constant on the regular restriction locus
   (`locallyConstant_inductionTransferFactor`). Inside this open set of `T_G`, take a
   compact open neighbourhood `B` of `ι(γ)`: a translate of the intersection of a
   small compact open subgroup of `G` with `T_G`. Put `B_i = e_i⁻¹(B)`.
3. *Tests.* `φ` is the indicator of `Ad(K_G)(B)`, and `f_i` is `c_i` times the
   indicator of `Ad(K_i)(B_i)`, where
   `c_i = Δ(γ) · m_G / m_i` with `m_G = μ_G(K_G)/τ_G(T_G ∩ K_G)` and
   `m_i = μ_H(K_i)/τ_i(T_i ∩ K_i)`. A compact open box is clopen, so its indicator
   is locally constant with compact support.

## Matching

Matching is checked with normalized centralizer and quotient measures on the two
regular loci (`exists_normalizedOrdinaryProfiles`). A common normalized measure on
a common centralizer gives matching for all admissible measures
(`KappaMatchAt.of_compatible`). Let `γ'` be a point of `H` with regular image.

- If `ι(γ')` is not conjugate to a point of `B`, both sides vanish. A conjugate of
  `ι(γ')` in `Ad(K_G)(B)`, or a conjugate of `γ'` in some `Ad(K_i)(B_i)`, would make
  `ι(γ')` conjugate to a point of `B`. For the second, `ι(s) = C^i e_i(s) C^{-i}`.
- Otherwise `ι(γ')` is conjugate to `ι(t)` with `t` in the centralizer of `γ` and
  `ι(t) ∈ B`. Since `ι(t)` is regular elliptic, `γ'` is conjugate in `H` to `σ^i t`
  for exactly one `i` (`isConj_restrictionEmbedding_iff`), say `γ' = h⁻¹ (σ^i t) h`.
  Then `ι(γ') = y⁻¹ ι(t) y` with `y = C^{-i} ι(h)`.
  - On the `G` side, the normalized weighted integral changes by `κ(det y)⁻¹`
    (`normalizedWeightedIntegral_eq_of_conj`), which is `κ(det C)^i` because
    `κ ∘ det` is trivial on `ι(H)`. At `ι(t)` the box gives `m_G`
    (`weightedOrbitalIntegral_conjugationBox`). All regular points of `T_G` have
    the centralizer `T_G`, so the normalized torus mass is the same at every point
    of `B` (`HasLargestCompactOpenSubgroup.haar_congr`). The transfer factor is
    conjugation invariant (`inductionTransferFactor_conj`), gains `κ(det C)^i` under
    `σ^i` (`inductionTransferFactor_entrywiseAut_pow_galoisConjugator`), and equals
    `Δ(γ)` at `t`.
    Since `κ(det C)² = 1`, the `G` side is `Δ(γ) m_G`.
  - On the `H` side, only `f_i` meets the orbit of `γ'`. A point of `B_j` conjugate
    to `γ'` has image under `e_j` conjugate to `ι(t)` in `G`. Class separation in `B`
    makes that image equal to `ι(t)`, so the point is `σ^j t`, and uniqueness gives
    `j = i`. The orbital integral moves to `σ^i t` with the normalized measures, and
    the box gives `m_i c_i = Δ(γ) m_G`.

## Integrals

By the box measure formula, `∫ φ dμ_G = |D_G(ι γ)| m_G τ_G(B)` and
`∫ f_i dμ_H = |D_H(σ^i γ)|_E m_i τ_i(B_i) c_i`. Here `τ_i(B_i) = τ_G(B)`, because
`e_i` carries normalized Haar measure to normalized Haar measure
(`HasLargestCompactOpenSubgroup.map_haar`). Moreover
`|D_H(σ^i γ)|_E = |N_{E/F} D_H(γ)|_F`, by Galois invariance of the norm and
`residueNormalizedAbsoluteValue_norm`, and
`Δ(γ)* Δ(γ) = |D_G(ι γ)|_F / |N_{E/F} D_H(γ)|_F` (`star_inductionTransferFactor_mul`).
Hence `(∫ f_i dμ_H) Δ(γ)* = ∫ φ dμ_G`. This common value is nonzero because the
box `Ad(K_G)(B)` is open, nonempty and compact.
