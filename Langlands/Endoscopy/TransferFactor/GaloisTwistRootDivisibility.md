# `s_T` on Galois twists, from divisibility by the roots of `G`

Module `Langlands.Endoscopy.TransferFactor.GaloisTwistRootDivisibility`.

## Source and purpose

Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of Math. 184 (2016), proof of
Proposition 5.6, compares the element `s_T` of the dual of a maximal torus along two admissible
choices. The module `Langlands.Endoscopy.TransferFactor.WeylTwistCorootSpan` proves
`sT_galoisTwist_eq_one`, in which the divisibility hypothesis on the twisted cocharacter is
stated for the pinned roots of the endoscopic group `H`. This module derives a version with the
hypothesis stated for the roots of the maximal torus `T'_K` in `G_K`.

In the application in `Langlands.Endoscopy.Rigid.CommonTorsionObject`, restricting the lifted
cocharacter to the characters that annihilate a set `P` of pairs of points gives
`k ∣ ⟨ψ, ν₂⟩` for every character `ψ` of `S₂` trivial on every second component of `P`.
Indeed, `ψ ∘ pr₂` annihilates `P`. In `Langlands.Endoscopy.Rigid.CommonTorsionTwist` the
images of those second components are central in `G(K)`. Transport from `S₂` to `T'`
acts by conjugation in `G(K)`, so the transported points are still central. Every root
of `T'_K` in `G_K` is trivial on them. Its pullback to `S₂` therefore satisfies the
divisibility condition, giving the hypothesis used here.

## Setting and notation

- `F` is a nonarchimedean local field and `K` a separable closure. Both divisibility lemmas
  assume `Weil.IsQuasiSplitTransferData`. Base change along `algebraBaseMap F K` is the
  functor `GroupScheme.baseChange` for group schemes and `CommGroupScheme.baseChange` for
  commutative group schemes; below both are written with a subscript `K`.
- `c : QuasiSplitChoice F K L G H` consists of maximal tori `c.torus` of `G` and `c.torusH` of
  `H` over `F`, with inclusions `c.inclusion`, `c.inclusionH`, the embedding
  `c.embedding : c.torusH → c.torus`, the root datum `c.rootDatum` and the element `c.sT`.
  `IsQuasiSplitChoice … γH γG c` says that `c` is admissible at `(γH, γG)`.
- `IsConjugatingIso dH c.inclusionH hH eH` says that the isomorphism `eH` from the pinned torus
  of `H` onto `(c.torusH)_K` is conjugation by `hH ∈ H(K)` (module
  `Langlands.Endoscopy.TransferFactor.SplittingInvariant`).
- `roots i` is the set of roots of a torus `T` in `G` along `i : T → G`, `latticePairing` the
  pairing of characters with cocharacters, and `cocharacterLattice.galoisRepresentation F K T σ`
  the action of `σ ∈ Gal(K/F)` on the cocharacters of `T_K`.

## Contents

- A local instance: the base change of an affine group scheme is affine.
- `dvd_pinnedRoot_of_dvd_roots`: let `c` be admissible, `eH` a conjugating isomorphism of the
  pinned torus of `H` onto `(c.torusH)_K`, and `m` a cocharacter of `(c.torusH)_K`. If an integer
  `k` divides `⟨χ, f_* m⟩` for every root `χ` of `(c.torus)_K` in `G_K`, where
  `f = c.embedding`, then `k` divides the pairing of `eH⁻¹ m` with every pinned root of `H`.
- `sT_eq_one_of_galoisTwist_of_dvd_roots`: let `K` be algebraically closed, `H` smooth, `c`, `c'`
  admissible choices with `c.embedding` an isomorphism, `e`, `e'` isomorphisms of the pinned torus
  of `G` onto `(c.torus)_K`, `(c'.torus)_K`, and `eH`, `eH'` conjugating isomorphisms for `H` with
  `f_* eH = e ∘ ℓ` and `f'_* eH' = e' ∘ ℓ` on cocharacters (`f' = c'.embedding`). Put
  `φ = e ∘ e'⁻¹`. Let `b` be a cocharacter of `(c'.torusH)_K`, `ν = f'_* b`, and `k ≠ 0` an
  integer dividing `⟨χ, ν⟩` for every root `χ` of `(c'.torus)_K` in `G_K`. If a cocharacter `x`
  of `(c.torus)_K` satisfies `k x = σ(ν) φ - σ(ν φ)`, then `c.sT x = 1`.

## Proof

`dvd_pinnedRoot_of_dvd_roots`:

1. `ConjugatingIsoRoots.square` (module `Langlands.Endoscopy.TransferFactor.ConjugatingIsoRootsProof`)
   and `IsRootDatumOf.torusTransport` transport the pinned root
   datum of `H` along `eH` to a root datum `P` of `(c.torusH)_K` in `H_K`.
2. `exists_coroot_eq_of_isQuasiSplitChoice` (module
   `Langlands.Endoscopy.TransferFactor.AdmissibleEmbeddingTransport`) gives, for the pinned root
   `j`, an index `a` of `c.rootDatum` with `⟨root a, f_* y⟩ = ⟨P.root j, y⟩` for all `y`.
3. `torusTransportRootDatum_pairing` identifies `⟨P.root j, m⟩` with the pairing of the pinned
   root `j` with `eH⁻¹ m`. Admissibility of `c` identifies `⟨root a, f_* m⟩` with the lattice
   pairing of a root of `(c.torus)_K` in `G_K` with `f_* m`, which `k` divides by hypothesis.

`sT_eq_one_of_galoisTwist_of_dvd_roots`:

1. From the two compatibilities with `ℓ`, `(f'_* b') φ = f_*(eH ∘ eH'⁻¹ b')` for every cocharacter
   `b'` of `(c'.torusH)_K`.
2. The Galois action commutes with `f'_*` (`galoisRepresentation_postcompose`), the pairing is
   Galois-equivariant (`latticePairing_galoisRepresentation_right`), and `σ⁻¹` permutes the roots
   (`mem_roots_galois_iff`). So `k` divides the pairing of `σ(ν)` with every root of
   `(c'.torus)_K`, and `dvd_pinnedRoot_of_dvd_roots` for `c'` gives the divisibility hypothesis
   of `sT_galoisTwist_eq_one` at `σ(b)`.
3. By step 1, `k x = -f_* d` with
   `d = σ(eH ∘ eH'⁻¹ b) - eH ∘ eH'⁻¹ σ(b)`. Put `x_H = -(f_*)⁻¹ x`; then `k x_H = d`, since `f_*`
   is injective.
4. `sT_galoisTwist_eq_one` gives `c.sT (f_* x_H) = 1`, that is `c.sT(-x) = 1`, hence
   `c.sT x = 1`.
