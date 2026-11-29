# Weyl representatives normalizing a maximal split torus

`IsWeylConjugation.exists_mul_levi_mem_normalizerPoints`. Let `F` be a field and `G` a group scheme
affine over `F`, let `T` be a commutative group scheme and `i : T → G` a monomorphism that is a
maximal split torus (`IsMaximalSplitTorus i`), let `ν` be a cocharacter of `T` and `J`, `J'` sets of
characters of `T`. Let `p : P → G`, `l : M → P`, `q : Q → G`, `l' : M' → Q` be homomorphisms and
`(w, c)` a Weyl conjugation (`IsWeylConjugation p l q l' w c`). Assume that

- `l` is a rational Levi subgroup of `P` (`IsRationalLeviSubgroup l`);
- `l ≫ p` is a closed subgroup of `G` whose image is `standardLevi i ν J`;
- `l' ≫ q` is a closed subgroup of `G` whose image is `standardLevi i ν J'`.

Then there is a rational point `z` of `M` such that `w z` (with `z` mapped to `G` by `l ≫ p`)
belongs to `normalizerPoints i`: there is an automorphism `σ` of `T` with
`i ≫ Int(w z) = σ ≫ i`.

In J. Bernstein and E. Lapid, *On the meromorphic continuation of Eisenstein series*, J. Amer.
Math. Soc. 37 (2024), §2.1, p. 190, `W(P, Q)` is the set of cosets `w M_P(F)` of elements
`w ∈ G(F)` with `w M_P w⁻¹ = M_Q`, and the intertwining operators of §2.2 are indexed by
`W(P, Q)`. The Library theorem `intertwiningRightLeviRepresentative` is the corresponding formal
statement: for a rational point `z` of `M`, the pair `(w z, c ≫ Int_M(z)⁻¹)` is again a Weyl
conjugation, with the same Weyl parameter map and the same normalized intertwining operator on
functions left invariant under `U(𝔸)M(F)`. Together with the theorem of this module it allows
the representative to be taken in `normalizerPoints i`.

## Proof

Since the images of `l ≫ p` and `l' ≫ q` are standard Levi functors of `i`, the torus factors
through both: `standardLeviTorusFactor` gives `τ : T → M` and `τ' : T → M'` with
`τ ≫ l ≫ p = i` and `τ' ≫ l' ≫ q = i` (`standardLeviTorusFactor_comp`). By the Weyl conjugation
identity `c ≫ l ≫ p = l' ≫ q ≫ Int(w)⁻¹`, the homomorphism `τ' ≫ c : T → M` satisfies
`(τ' ≫ c) ≫ l ≫ p = i ≫ Int(w)⁻¹`. Both `τ` and `τ' ≫ c` are maximal split tori of `M`: their
composites with the closed subgroup `l ≫ p` are `i` and `i ≫ Int(w)⁻¹`, which are maximal split
tori of `G` (`IsMaximalSplitTorus.comp_iso`), and `IsMaximalSplitTorus.of_comp` descends this to
`M`. The group `M` is connected reductive because `l` is a rational Levi subgroup, so the Library
theorem `maximalSplitTorusConjugacy` gives a rational point `z` of `M` and an automorphism `e` of
`T` with `τ ≫ Int_M(z) = e ≫ τ' ≫ c`. Then, by `innerIso_mul_hom` and `innerIso_hom_comp`,
`i ≫ Int(w z) = τ ≫ Int_M(z) ≫ l ≫ p ≫ Int(w) = e ≫ i ≫ Int(w)⁻¹ ≫ Int(w) = e ≫ i`,
so `w z` normalizes `i` through `e`.
