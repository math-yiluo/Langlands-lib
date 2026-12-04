# Supercuspidal coefficients from the inducing group

Let `K` be a nonarchimedean local field with ring of integers `O = 𝒪[K]` and
uniformizer `ϖ`, let `N > 0`, `ζ ∈ M_N(O)`, `a ≥ 1`, and let
`J = Kˣ O[ζ]^× K_a` be the inducing group (`inducingGroup ζ hϖ a`), with
`K_a` the principal congruence subgroup (`principalCongruence hϖ a`).
Assume that the reduction of `ζ` modulo `ϖ` satisfies `IsRigidResidue`, that
the additive character `ψ` of `K` is trivial on `ϖ O` and nontrivial on `O`,
and put `β = ϖ^{1-2a} ζ`. Let `Λ'` be a character of `J` with open kernel
whose restriction to `K_a` is `ψ_β · (λ ∘ det)` for a character `λ` of `Kˣ`.
This module shows that the compact induction of `Λ'` to `GL_N(K)` is
irreducible and supercuspidal. Let `M'` be a subgroup of `J` containing
`K_a` and the scalar `ϖ`; then the quotient `J ⧸ M'` is finite and
commutative. For a function `f` on this quotient, the function
`g ↦ Λ'(g) f(g M')` on `J`, extended by zero, is a finite linear combination
of matrix coefficients of irreducible supercuspidal representations of
`GL_N(K)`. The expansion is by the characters of the finite abelian group
`J ⧸ M'`.

The hypotheses are needed. Take `ζ = 0` (excluded by `IsRigidResidue`),
trivial `λ` and `N ≥ 2`. The character on `K_a` is then trivial, and every
element of `GL_N(K)` intertwines it, including `diag(ϖ, 1, …, 1) ∉ J`. The
compact induction of the trivial character of `J = Kˣ K_a` has the trivial
representation as a proper quotient: summing a function over the infinitely
many cosets of `J` gives a nonzero invariant linear form.

Henniart–Herb, *Automorphic induction for GL(n)*, Appendix A.1 (printed
p. 185), cite Gérardin [Ge] for the irreducible admissible supercuspidal
representation attached to their inducing character (see the Source section).
Here irreducibility and supercuspidality are proved from the intertwining
criterion `mem_inducingGroup_of_intertwines` (module
`Langlands.BaseChange.AuxiliaryBetaCharacter`, resting on the trace duality
of `Langlands.BaseChange.AuxiliaryTraceDuality`) and the compact-induction
lemmas of `Langlands.BaseChange.AuxiliaryCompactInduction`.

## Statements

* `CharacterGluing.mem_span_mul_characters` (a general group-theoretic
  statement): let `M` be a normal subgroup of a subgroup `J` of a group `G`
  with `J ⧸ M` finite and commutative, and let `Λ` be a complex character of
  `J`. For every function `f` on `J ⧸ M`, the function `g ↦ Λ(g) f(gM)` on
  `J`, extended by zero to `G`, lies in the complex span of the functions
  `Λχ` on `J` extended by zero, for characters `χ` of `J` trivial on `M`.
* `determinantNorm_eq_one_of_mem_range`: elements of the image of `GL_N(O)`
  have `|det| = 1`.
* `mem_inducingCore_of_mem_ker_determinantNorm`,
  `isCompact_inducingGroup_inter`: an element of `J` with `|det| = 1` lies in
  the compact open subgroup `O[ζ]^× K_a` (`inducingCore`), so
  `J ∩ {|det| = 1}` is compact.
* `principalCongruence_le_inducingGroup`: `K_a ≤ J`.
* `mem_inducingGroup_of_intertwines_char`: if a character `Λ'` of `J`
  satisfies `Λ'(k) = ψ_β(k) λ(det k)` for `k ∈ K_a`, with `ψ` trivial on
  `ϖ O` and nontrivial on `O`, `β = ϖ^{1-2a} ζ`, and the residue of `ζ`
  satisfying `IsRigidResidue`, then every element of `GL_N(K)` intertwining
  `Λ'|_{K_a}` lies in `J`.
* `isIrreducible_charInduced_inducingGroup`,
  `isSupercuspidal_charInduced_inducingGroup`: for such `Λ'` with open
  kernel, the compact induction of `Λ'` from `J` to `GL_N(K)` is irreducible
  and supercuspidal.
* `conj_mem_principalCongruence`: conjugation by the image of `GL_N(O)`
  preserves `K_a`. `commutator_mul_mem` and `commutator_central_mul` are
  group-theoretic commutator identities, and
  `commutator_mem_principalCongruence` shows that every commutator of two
  elements of `J` lies in `K_a`.
* For a subgroup `M'` of `J` containing `K_a`:
  `normal_of_principalCongruence_le` (`M'` is normal) and
  `quotient_comm_of_principalCongruence_le` (`J ⧸ M'` is commutative). If
  moreover `M'` is open and contains the scalar `ϖ`, then `J ⧸ M'` is finite
  (`quotient_finite_of_scalar_mem`).
* `IsSupercuspidalCoefficient f` says that `f` is a matrix coefficient
  `g ↦ ℓ(ρ(g) w)`, with `ℓ` a smooth vector of the algebraic dual, of an
  irreducible smooth supercuspidal representation `ρ` of `GL_N(K)` on a
  complex vector space in the universe of `K`.
* `mem_span_isSupercuspidalCoefficient`: for `Λ'` as above with open kernel,
  an open subgroup `M'` of `J` containing `K_a` and the scalar `ϖ`, and any
  function `f` on `J ⧸ M'`, the function `g ↦ Λ'(g) f(g M')` on `J`,
  extended by zero, lies in the span of the functions satisfying
  `IsSupercuspidalCoefficient`.

## Proof

1. *Fourier expansion.* The commutative group structure on `J ⧸ M` is
   obtained from the hypothesis that the quotient is commutative. The
   characters of the finite abelian group `Additive (J ⧸ M)` form a basis of
   the functions on it (`AddChar.complexBasis`). The linear map sending a
   function `f` to `g ↦ Λ(g) f(gM)` (extended by zero) sends a character `ψ`
   to `Λ χ` with `χ = ψ ∘ (J → J ⧸ M)`, trivial on `M`.
2. *Compactness.* An element of `J` is `z c` with `z ∈ Kˣ` scalar and
   `c ∈ O[ζ]^× K_a`. Since `|det c| = 1`, `|det(z c)| = |z|^N`, so
   `|det| = 1` forces `|z| = 1`, i.e. `z ∈ Oˣ`, and the scalar `z` lies in
   `O[ζ]^×`. Hence `J ∩ {|det| = 1} = (O[ζ]^× K_a) ∩ {|det| = 1}`, closed in
   a compact set.
3. *Intertwining.* If `x` intertwines `Λ'|_{K_a}`, then for `h` and
   `xhx⁻¹` in `K_a`, the factor `λ(det h)` is the same on both sides, since
   the determinant is conjugation invariant; cancelling it shows that `x`
   intertwines `ψ_β`, so `x ∈ J` by `mem_inducingGroup_of_intertwines`.
4. *Irreducibility and supercuspidality* follow from
   `AuxiliaryInduction.isIrreducible_charInduced` (with the compact open
   subgroup `K_a`) and `AuxiliaryInduction.isSupercuspidal_charInduced`,
   using step 2.
5. *The quotient.* By `exists_polyUnits_mul_of_mem_inducingCore`, every
   element of `J` is `z u k` with `z ∈ Kˣ` central, `u ∈ O[ζ]^×` and
   `k ∈ K_a`. Since `O[ζ]^×` is commutative and normalizes `K_a` (it lies in
   the image of `GL_N(O)`, where `K_a` is the image of the kernel of
   reduction modulo `ϖ^a`), the commutator of `z u k` and `z' u' k'` lies in
   `K_a`. Hence every subgroup `M'` containing `K_a` is normal with
   commutative quotient. Every `z ∈ Kˣ` is `ϖ^n` times a unit of `O`, and the
   scalar of a unit lies in `O[ζ]^×`; so if `M'` contains the scalar `ϖ`,
   every coset of `M'` meets the compact set `O[ζ]^× K_a`. The quotient is
   discrete because `M'` is open, hence finite.
6. *Expansion.* By step 1, the function is a combination of functions
   `Λ' χ` on `J` extended by zero, with `χ` trivial on `M'`. Each `Λ' χ`
   has open kernel and agrees with `Λ'` on `K_a`, so by steps 3 and 4 its
   compact induction is irreducible and supercuspidal, and
   `AuxiliaryInduction.exists_coefficient_charInduced` exhibits `Λ' χ`
   (extended by zero) as a matrix coefficient with a smooth functional.

## Source

G. Henniart and R. Herb, *Automorphic induction for GL(n) (over local
non-archimedean fields)*, Duke Math. J. 78 (1995), 131–192, Appendix A.1,
printed pp. 185–186. `henniart-herb-1995-induction`, SHA-256
`5e753525048b08007d9605baa9019c8e792512887305ec2e39ae9c3bee6a963e`.

The reference [Ge] of Henniart–Herb (bibliography, printed p. 190) is
P. Gérardin, *Cuspidal unramified series for central simple algebras over
local fields*, in *Automorphic Forms, Representations, and L-Functions I*,
Proc. Sympos. Pure Math. 33, Amer. Math. Soc., Providence, 1979, 157–170.
This module does not use it; the citation is recorded from the
Henniart–Herb bibliography.
