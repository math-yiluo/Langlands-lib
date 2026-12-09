# Orbits of a standard parabolic subgroup on the Borel cosets of `GL_r`

Module `Langlands.Group.GL.BorelParabolicOrbits`, namespace
`Langlands.GeneralLinear.BorelParabolicOrbits`.

The module provides the group theory behind the unfolding of a Borel Eisenstein series against a
pseudo-Eisenstein series along a standard parabolic subgroup `P`: the decomposition of `B \ G`
into `P`-orbits and the Bruhat representatives that increase on the blocks of `P` (the rational
Bruhat decomposition with minimal representatives, as in Mœglin–Waldspurger II.1.7, printed p. 92,
(1)–(2)), the cut pattern groups used to average over fibres, and a block radical witnessing that
`P` is not the Borel subgroup.

Notation: `B = (singletons r).parabolic R` is the upper triangular subgroup, `P.parabolic R` the
standard block parabolic subgroup of shape `P : BlockShape r`, `permutation r R w` the permutation
matrix of `w : Equiv.Perm (Fin r)`, and `blockIndex P i` the block of the coordinate `i`.

## Double cosets and orbits (section `DoubleCosets`, any group `G` with subgroups `B`, `P`)

- `doubleCosetSetoid B P`: the equivalence relation `y ∈ B x P`.
- `cosetStabilizer B P g = P ⊓ g⁻¹ B g`, the stabilizer in `P` of the coset `B g`;
  `mem_cosetStabilizer`: `x ∈ cosetStabilizer B P g ↔ x ∈ P ∧ g x g⁻¹ ∈ B`;
  `cosetStabilizer_le`: it lies in `P`.
- `cosetOrbitMap B P rep ⟨O, δ⟩`: for a choice `rep O` of an element of each double coset `O`
  and a right coset `δ` of `cosetStabilizer B P (rep O)` in `P` with chosen representative `δ̄`,
  the coset `B · rep O · δ̄`.
- `bijective_cosetOrbitMap`: if `rep O` lies in `O` for every `O`, then `cosetOrbitMap` is a
  bijection from the pairs `(O, δ)` onto `B \ G`.
- `bijective_mul_out H`: `(h, δ) ↦ h · δ̄` is a bijection `H × (H \ G) → G`.

Proof of `bijective_cosetOrbitMap`: the coset `B · rep O · δ̄` lies in the double coset `O`, so the
first component is determined; two cosets `B · rep O · δ̄` and `B · rep O · δ̄'` agree exactly when
`δ̄ δ̄'⁻¹` lies in `P ∩ (rep O)⁻¹ B (rep O)`, that is when `δ = δ'`. For surjectivity, a coset
`B γ` with `γ = b · rep O · q` is the image of `(O, δ)` with `δ` the coset of `q`.

## Block-increasing permutations (sections `Ring` and `Bruhat`)

- `IsBlockIncreasing P w`: `w a < w b` whenever `a < b` lie in the same block of `P`.
- `borel_le_parabolic`: `B ≤ P.parabolic R`.
- `cosetStabilizer_le_borel`: for `w` increasing on the blocks of `P`, the stabilizer
  `P ∩ w⁻¹ B w` of the coset of `permutation r R w` lies in `B`.
- `entry_ne_zero_of_mem_cosetStabilizer`: for such `w`, a matrix `s` of this stabilizer has
  `s i k ≠ 0` only when `i ≤ k` and `w i ≤ w k`.
- `exists_blockIncreasing_bruhat`: over a field `K`, every `γ ∈ GL_r(K)` is
  `b · permutation r K w · q` with `b ∈ B`, `q ∈ P.parabolic K` and `w` increasing on the blocks of
  `P`.
- `orbitPermutation P O`: a choice of such a `w` for the double coset `O = B γ P`, with
  `orbitPermutation_isBlockIncreasing` and `mk_permutation_orbitPermutation` (the permutation
  matrix of `orbitPermutation P O` lies in `O`).

Proofs. For `cosetStabilizer_le_borel`, let `x ∈ P` with `w x w⁻¹ ∈ B` and `j < i`. If `i` and `j`
lie in different blocks, then `x i j = 0` because `x ∈ P`. If they lie in the same block, then
`w j < w i`, and `x i j` is the entry `(w i, w j)` of `w x w⁻¹` (`permutation_conjugate_entry`),
which vanishes. `entry_ne_zero_of_mem_cosetStabilizer` reads the conditions `s ∈ B` and
`w s w⁻¹ ∈ B` in the same way. `exists_blockIncreasing_bruhat` starts from the Bruhat factorization
`γ = a · permutation u · b` with `a`, `b` upper triangular (`fieldUpperBruhatFactorizationTheorem`),
chooses `c` in the Weyl group of the blocks with `u ∘ c` increasing on every block
(`exists_blockWeyl_strictMono`), and writes `γ = a · permutation (u c) · (permutation c⁻¹ · b)`, the
last factor lying in `P` (`permutation_mem_parabolic_of_mem_blockWeyl`).

## Cut pattern groups (section `Pattern`)

For a cut `a : ℕ` and a permutation `w`:

- `cutPattern a w i j`: `i < a ≤ j` and `w i < w j`; `cutPattern_trans` (vacuous transitivity) makes
  it a unitriangular pattern, and `CutPattern R a w` is the corresponding subgroup
  `unitriangularPattern` of the upper unitriangular group: the unitriangular matrices whose
  off-diagonal entries lie at cut-pattern positions.
- `cutPattern_weylPlus`, `cutPattern_le_weylPlus`: `CutPattern R a w ≤ WeylPlus R w`, the pattern
  group of the positions `(i, j)` with `i < j` and `w i < w j`.
- `conj_mem_upperUnipotent`, `conj_mem_cutPattern`: if the nonzero entries of `s` and of `s⁻¹` lie
  at positions `(i, k)` with `i ≤ k` and `w i ≤ w k`, then `s v s⁻¹` lies in `CutPattern R a w` for
  every `v ∈ CutPattern R a w`. `cutPatternConj s hs hs'` is this conjugation as an endomorphism
  of `CutPattern R a w`, and `cutPatternConj_val` gives its value.

Proof: in `s v s⁻¹ = 1 + s (v - 1) s⁻¹`, a nonzero term `s i k (v - 1) k l s⁻¹ l j` forces
`i ≤ k < a ≤ l ≤ j` and `w i ≤ w k < w l ≤ w j`, so `(i, j)` is a cut-pattern position; the
remaining entries of `s v s⁻¹` are those of the identity.

## A non-Borel shape (section `NonSingleton`)

- `exists_lt_blockIndex_eq_of_ne_singletons`: a shape `P ≠ singletons r` has coordinates `i < j`
  in one block (otherwise `blockIndex P` is injective and `P` is the singleton shape).
- `exists_blockUnipotent_not_mem_unipotentSubgroup`: over a nontrivial commutative ring `R`, for
  `P ≠ singletons r` there are `a + b = r` with `0 < a`, `0 < b` and a matrix `X` with
  `blockUnipotent h X ∉ P.unipotentSubgroup R`. One takes `a = i + 1` and `X` with the single
  entry `1` at the position of `(i, j)`; that entry of `blockUnipotent h X` lies inside a diagonal
  block of `P`.
