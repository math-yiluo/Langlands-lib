# The inducing character

Let `K` be a nonarchimedean local field with ring of integers `O = 𝒪[K]`
and uniformizer `ϖ`, let `n` be a nonempty finite index type with
`N = card n`, `ζ ∈ M_n(O)`, and `a ≥ 1`. Assume that

* `χ'` is a smooth character of `Kˣ` (its kernel is open);
* the additive character `ψ` of `K` is trivial on `ϖ O`;
* `N ≠ 0` in `K`;
* no nontrivial `N`-th root of unity in `Kˣ` is congruent to `1` modulo
  `ϖ^a`.

Under these hypotheses, this module constructs a character `Λ` of the
inducing group `J = Kˣ O[ζ]^× K_a` (`inducingGroup ζ hϖ a`) and a character
`λ` of `Kˣ` with open kernel such that

* `Λ(z) = χ'(z)⁻¹` for scalars `z ∈ Kˣ`;
* `Λ(k) = ψ_β(k) λ(det k)` for `k ∈ K_a`, where `ψ_β` is the character
  `betaChar` of `Langlands.BaseChange.AuxiliaryBetaCharacter` with
  `β = ϖ^{1-2a} ζ`;
* the kernel of `Λ` is open.

The last two hypotheses are used only to find `λ` (step 1 of the proof):
they make the `N`-th power map injective on the scalars in `K_a` and let
`exists_powerTwist` extract an `N`-th root of a character.

This realizes the inducing characters of Henniart–Herb, *Automorphic
induction for GL(n)*, Appendix A.1 (printed pp. 185–186), with the twist by
`λ ∘ det` used in the Library statement
`Langlands.BaseChange.CyclicInductionAuxiliaryMatchingStatement` to obtain
the prescribed central character. The proof is internal.

## Statements

* `continuous_scalar`, `scalar_injective`, `det_scalar`: the scalar
  embedding `Kˣ → GL_n(K)` is continuous and, for nonempty `n`, injective,
  and `det(z) = z^N`.
* `scalarMul H` is the subgroup `Kˣ H` of products of scalars with elements
  of a subgroup `H`, with `mem_scalarMul`, `le_scalarMul`,
  `scalar_mem_scalarMul`, `scalarMul_mono`, and `scalarMul_comm` (it is
  commutative when `H` is). The inducing group is `scalarMul` of
  `inducingCore` (`scalarMul_inducingCore_eq`).
* `scalar_mem_polyUnits_of_mem_range`: a scalar matrix in the image of
  `GL_n(O)` is the scalar of a unit of `O`, and lies in `O[ζ]^×`.
* `mem_ker_levelIdeal_iff`, `principalCongruence_antitone`: membership in
  the kernel of reduction modulo `ϖ^a`, and `K_b ≤ K_a` for `a ≤ b`.
* `betaChar_eq_one_of_mem`: `ψ_β` is trivial on `K_{2a}`.
* `scalar_conj`, `commute_of_mem_polyUnits`: scalars are central, and
  elements of `O[ζ]^×` commute with `ζ`.
* `exists_inducingCharacter_of_twist`: for given characters `χ'` and `λ` of
  `Kˣ`, `λ` with open kernel, such that `χ'(z)⁻¹ = ψ_β(z) λ(z^N)` for the
  scalars `z ∈ K_a`, there is a character `Λ` of `J` with open kernel, equal
  to `χ'⁻¹` on scalars and to `ψ_β · (λ ∘ det)` on `K_a` (steps 2–6 below).
* `exists_inducingCharacter`: the existence of `Λ` and `λ` as above, both with
  open kernel, under
  the hypotheses that `ψ` is trivial on `ϖ O`, that `N ≠ 0` in `K`, and that
  no nontrivial `N`-th root of unity is congruent to `1` modulo `ϖ^a` (the
  hypothesis `hA1`).

## Proof

1. Let `U_a = {z ∈ Kˣ : z ∈ K_a}` and define `δ(z) = χ'(z)⁻¹ ψ_β(z)⁻¹` on
   `U_a`. Its kernel is open, since `χ'` has open kernel and `ψ_β` is trivial
   on `K_{2a}`. The `N`-th power map is injective on `U_a` by `hA1`, so
   `exists_powerTwist` gives `λ` with open kernel and `λ(z^N) = δ(z)`.
2. On `K_a` put `χ = ψ_β · (λ ∘ det)`.
3. On `C = Kˣ (O[ζ]^× ∩ K_a)`, glue the character `z ↦ χ'(z)⁻¹` of the
   scalars with `χ` on `O[ζ]^× ∩ K_a` (`CharacterGluing.exists_char_of_mul`).
   On a scalar `z ∈ K_a`, `χ(z) = ψ_β(z) λ(z^N) = χ'(z)⁻¹`, so the two agree on
   the intersection.
4. The group `B = Kˣ O[ζ]^×` is commutative and contains `C`, so the
   character of `C` extends to `B`
   (`Plancherel.exists_circle_character_extension`).
5. The inducing group is `B K_a` (`exists_polyUnits_mul_of_mem_inducingCore`),
   `B` normalizes `K_a`, and `χ` is invariant under conjugation by `B`:
   elements of `B` commute with `β`, and the determinant is
   conjugation-invariant. An element of `B ∩ K_a` lies in `O[ζ]^× ∩ K_a ⊆ C`,
   since its scalar part lies in the image of `GL_n(O)`. Gluing gives `Λ`.
6. `Λ` is trivial on the open subgroup of elements of `K_{2a}` whose
   determinant lies in the kernel of `λ`, so its kernel is open.

## Source

G. Henniart and R. Herb, *Automorphic induction for GL(n) (over local
non-archimedean fields)*, Duke Math. J. 78 (1995), 131–192, Appendix A.1,
printed pp. 185–186. `henniart-herb-1995-induction`, SHA-256
`5e753525048b08007d9605baa9019c8e792512887305ec2e39ae9c3bee6a963e`.
