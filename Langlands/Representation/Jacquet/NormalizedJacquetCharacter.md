# Character values of normalized and unnormalized Jacquet modules

Module `Langlands.Representation.Jacquet.NormalizedJacquetCharacter`, namespace
`Langlands.GeneralLinear.BlockShape`.

## Notation

Let `F` be a field and `B` a block shape of `n` (an ordered decomposition
`n = n_1 + ⋯ + n_k`). The Library defines

- `B.Levi F`, the product `∏_i GL_{n_i}(F)`, and `B.leviSubgroup F`, the subgroup of block
  diagonal matrices of `GL_n(F)`; `B.leviEquiv F : B.Levi F ≃* B.leviSubgroup F` sends a family
  of blocks to the block diagonal matrix, and `B.leviEquivContinuous F` is the same map as an
  isomorphism of topological groups when `F` is a topological ring;
- `B.unipotentSubgroup F`, the unipotent radical of the standard upper block parabolic
  `B.parabolic F`, as a subgroup of `GL_n(F)`, and
  `Jacquet.action ρ (B.unipotentSubgroup F) (B.leviSubgroup F) _`, the action of the block
  diagonal subgroup on the coinvariants `Jacquet.Coinvariants ρ (B.unipotentSubgroup F)` of a
  representation `ρ` of `GL_n(F)` (the unnormalized Jacquet module);
- for a positive character `δ : B.Levi F →* ℝ≥0ˣ`, the normalized Jacquet module
  `B.normalizedJacquetOf δ ρ`, the representation of `B.Levi F` on the Jacquet module
  `B.JacquetModule ρ` (the coinvariants of the unipotent radical in the restriction of `ρ` to
  `B.parabolic F`), with `m` acting by
  `δ(m)^{-1/2} ρ(m)` (Library theorem `normalizedJacquetOf_mk`);
- `B.jacquetModuleEquiv ρ`, the linear isomorphism between `B.JacquetModule ρ` and
  `Jacquet.Coinvariants ρ (B.unipotentSubgroup F)`;
- `Jacquet.inverseHalfCharacter δ`, the complex character `m ↦ δ(m)^{-1/2}`, and
  `twist χ ρ`, the representation `g ↦ χ(g) ρ(g)` on the space of `ρ`.

`HasCharacterValue ρ hρ g c` is the Library's local character value
(`Langlands.JacquetLanglands.HasCharacterValue`): for the Borel σ-algebra and every Haar
measure `μ`, the distribution character of the admissible representation `ρ` agrees with
`c · μ` on the test functions supported in some open neighbourhood of `g`.

## Statement

`NormalizedJacquetCharacterStatement` (universes `u` for the field and `v` for the
representation space) says the following. Let `F` be a field with a topology making it a
topological ring, `n` a natural number and `B` a block shape of `n` such that `B.Levi F` and
`B.leviSubgroup F` are Hausdorff, locally compact and totally disconnected. Let `δ` be a positive
character of `B.Levi F` whose kernel is open, and `ρ` a complex representation of `GL_n(F)`
whose normalized Jacquet module `B.normalizedJacquetOf δ ρ` is admissible. Then

- the unnormalized action `Jacquet.action ρ (B.unipotentSubgroup F) (B.leviSubgroup F) _` of
  the block diagonal subgroup is admissible, and
- for every `m ∈ B.Levi F` and `c ∈ ℂ`: if `B.normalizedJacquetOf δ ρ` has the character value
  `c` at `m`, then the unnormalized action has the character value `δ(m)^{1/2} c` at the block
  diagonal matrix `B.leviEquivContinuous F m`, where `δ(m)^{1/2}` is the nonnegative real square
  root `NNReal.sqrt (δ m)`.

The theorem `normalizedJacquetCharacter` proves the statement.

## Further results

- `normalizedJacquetOfUntwistEquiv δ ρ`: the twist of `B.normalizedJacquetOf δ ρ` by the inverse
  of `Jacquet.inverseHalfCharacter δ` is equivalent, through `B.jacquetModuleEquiv ρ`, to the
  pullback of the unnormalized action along `B.leviEquiv F`;
  `normalizedJacquetOfUntwistEquiv_apply` records that its underlying map is
  `B.jacquetModuleEquiv ρ`.
- `inverseHalfCharacter_inv_apply`: the inverse of `Jacquet.inverseHalfCharacter δ` takes the
  value `δ(m)^{1/2}` at `m`.
- `isOpen_ker_inverseHalfCharacter_inv`: this inverse has open kernel when `δ` has open kernel,
  since its kernel contains that of `δ`.
- `isAdmissible_action_of_normalizedJacquetOf`: the admissibility part of the statement.
- `hasCharacterValue_action_of_normalizedJacquetOf`: the character value part of the statement,
  for a given admissibility proof of the unnormalized action.

## Proof

On a generator `[v]` of the Jacquet module, the normalized action of `m` is
`δ(m)^{-1/2} [ρ(m) v]` (`normalizedJacquetOf_mk`); multiplying by `δ(m)^{1/2}` gives
`[ρ(m) v]`, which `B.jacquetModuleEquiv ρ` sends to the unnormalized action of the block diagonal
matrix of `m` on `[v]`. Since the generators span (`jacquetMk_surjective`), this gives the
equivalence `normalizedJacquetOfUntwistEquiv`.

Admissibility: the twist by a character with open kernel is admissible exactly when the original
representation is (`isAdmissible_twist_iff`), admissibility is invariant under equivalence
(`isAdmissible_iff_of_equiv`) and under pullback along an isomorphism of topological groups
(`isAdmissible_comp_continuousMulEquiv_iff`).

Character values: twisting by `(δ^{-1/2})⁻¹` multiplies the value at `m` by `δ(m)^{1/2}`
(`HasCharacterValue.twist` in `Langlands.Representation.Character.CharacterValueTransport`);
the equivalence preserves character values (`hasCharacterValue_iff_of_equivariant`); and the
value of the pullback along `B.leviEquivContinuous F` at `m` is the value of the unnormalized
action at `B.leviEquivContinuous F m`
(`hasCharacterValue_comp_continuousMulEquiv_iff`, same module).

## Source

L. Clozel, *The Schwartz space of a reductive p-adic group*, in *Harmonic Analysis on Reductive
Groups* (W. Barker and P. Sally, eds.), Progress in Mathematics 101, Birkhäuser, 1991, §3, proof
of Proposition 4, printed p. 107, passes from the character of the unnormalized Jacquet module
`π_N` (given by Casselman's theorem) to that of the normalized Jacquet module
`π̃_N = δ_P^{-1/2} π_N`. The statement here is the corresponding identity of character values,
`Θ_{π_N}(m) = δ_P(m)^{1/2} Θ_{π̃_N}(m)`, for the standard block parabolic subgroups of `GL_n`, with
an arbitrary positive character `δ` with open kernel in place of the modulus `δ_P`, and for the
Library's local character values.
