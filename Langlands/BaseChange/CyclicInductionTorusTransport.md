# Galois transport of a regular torus under restriction of scalars

Let `E/F` be a cyclic extension of degree `d` with generator `σ`, `b` an `F`-basis of
`E`, and `ι : GL_m(E) → GL_{md}(F)` the restriction-of-scalars embedding
(`restrictionEmbedding b m`). Write `C` for the Galois conjugator
`cyclicInductionGaloisConjugator b m σ`, which satisfies `ι(σ x) = C ι(x) C⁻¹`.

## Statements

- `HasLargestCompactOpenSubgroup.haar_congr`: if two subgroups `S` and `S'` of a
  topological group are equal, their normalized Haar measures give the same mass
  to the set of points satisfying any predicate on the ambient group. Since
  `HasLargestCompactOpenSubgroup` is a proposition, the proof substitutes the
  equality and closes by reflexivity. It applies to the centralizers of two regular
  points of the same torus, which are equal subgroups
  (`WeylTorus.glCentralizer_eq_of_regularPoint`).
- `restrictionEmbedding_entrywiseAut_pow_eq_conj`: `ι(σ^i x) = C^i ι(x) C^{-i}`, by
  induction on `i` from the case `i = 1`. `conj_restrictionEmbedding_entrywiseAut_pow`
  is the rearranged form `C^{-i} ι(σ^i x) C^i = ι(x)`.
- `restrictionEmbedding_injective'`: `ι` is injective, since the underlying matrix
  algebra homomorphism is injective.
- `kappa_determinant_cyclicInductionGaloisConjugator_sq`: `κ(det C)² = 1`. The
  determinant of `C` is `(-1)^{m(d-1)}`
  (`determinant_cyclicInductionGaloisConjugator`), and its square is `1`.
- `galoisTorusEquiv`: for `γ ∈ GL_m(E)` such that `ι(σ^i γ)` is regular semisimple,
  the topological group isomorphism from the centralizer of `σ^i γ` in `GL_m(E)` to
  the centralizer of `ι(γ)` in `GL_{md}(F)`, given by `s ↦ C^{-i} ι(s) C^i`. It is
  composed of three isomorphisms. The first is restriction of scalars onto the
  centralizer of `ι(σ^i γ)` (`restrictionCentralizerEquiv`). The second is
  conjugation by `C^i` (`twistedCentralizerConj`). The third identifies the
  resulting centralizer, of `C^{-i} ι(σ^i γ) C^i = ι(γ)`, with that of `ι(γ)`
  (`subgroupContinuousMulEquivOfEq`). `galoisTorusEquiv_apply_coe` records the
  formula, `restrictionEmbedding_eq_galoisTorusEquiv` the inverse relation
  `ι(s) = C^i e(s) C^{-i}`, and `restrictionEmbedding_galoisTorusEquiv_symm` the
  same relation for the inverse map.

## Use

In the elliptic comparison of Henniart–Herb, *Automorphic induction for GL(n) (over
local non-archimedean fields)*, §3.11 (printed pp. 144–146), the regular elliptic
orbit of `ι(γ)` meets `GL_m(E)` in the orbits of the Galois conjugates `σ^i γ`. The
isomorphism above carries a torus neighbourhood of `σ^i γ` onto one of `ι(γ)`.
Because it is an isomorphism of topological groups, it carries the normalized
Haar measure of one centralizer to that of the other
(`HasLargestCompactOpenSubgroup.map_haar`), so the torus volumes on the two sides
agree.
