# Fixed vectors in unramified families of normalized inductions

The module `Langlands.Representation.Induction.ClosedSemidirectLaurentTwist` (namespace
`Langlands.ClosedSemidirect.LaurentTwist`) works with a closed semidirect triple
`T : ClosedSemidirect.Triple G`, written `P = MU`, a character `χ` of `T`, a smooth
representation `A` of `M` and a compact open subgroup `K` of `G`. It considers the twists of
`A` by characters

    ψ i = c i ^ ν · ψ₀,

where `ν : M →* Multiplicative ℤ` is a homomorphism to the integers, `ψ₀` is a character with
open kernel and `c i` are nonzero complex numbers. The hypothesis on `ν` used throughout is

    hν : ∀ x p, x⁻¹ p x ∈ K → ν (projection p) = 1,

that is, `ν ∘ projection` is trivial on `P ∩ x K x⁻¹` for every `x`. When `P \ G` is compact,
the module identifies the `K`-fixed vectors of all the normalized inductions of the twists
`A ⊗ ψ i` with those of `A ⊗ ψ₀`. After this identification the operators `v ↦ e_K (g v)` form
a Laurent family in `c`. With the linear algebra of
`Langlands.LinearAlgebra.LaurentFamilySpecialization`, it follows that intertwiners on
`K`-fixed vectors specialize from infinitely many members of such a family to all of them.

## Level functions on `G`

Section `Level` only needs a group `G`, subgroups `P` and `K`, and `μ : P →* Multiplicative ℤ`.
The level is an integer-valued function on `G`, not on the double cosets `P \ G / K`. It is
defined from a chosen representative of each double coset `P x K`. Under the kernel condition
below, it changes by `μ` under left multiplication by `P` and is invariant under right
multiplication by `K`.

- `levelWitness P K x` is an element `h ∈ P` with `out = h x k` for some `k ∈ K`, where `out` is
  the chosen representative of the double coset `P x K` (`DoubleCoset.mk_out_eq_mul`).
- `level P K μ x = -μ(levelWitness P K x)`, read additively in `ℤ`.
- `shift P K μ g x = level (x g) - level x`.

Assume `μ` is trivial on `P ∩ x K x⁻¹` for every `x`. Then `map_eq_of_mul_eq` shows that
`a x k = b x k'` with `a, b ∈ P` and `k, k' ∈ K` forces `μ a = μ b`, since
`x⁻¹ (b⁻¹ a) x = k' k⁻¹ ∈ K`. Hence:

- `level_mul`: `level (p x) = μ p + level x` for `p ∈ P`;
- `level_mul_mem`: `level (x k) = level x` for `k ∈ K`;
- `shift_mul`: `shift g (p x) = shift g x`;
- `shift_mul_mem`: `shift g (x k) = shift g x` when `k ∈ K` and `g⁻¹ k g ∈ K`.

## Kernel condition and finiteness

Section `Kernel` assumes that `G` is a topological group.

`map_eq_one_of_conj_mem` gives the hypothesis `hν` from topology. Let `P` be closed, `K` a
compact subgroup and `μ : P →* Multiplicative ℤ` with open kernel. If `x⁻¹ p x ∈ K` then
`μ p = 1`. The set `S` of `q ∈ P` with `x⁻¹ q x ∈ K` is the preimage of the compact set
`x K x⁻¹` under the closed embedding `P → G`, so it is compact. The function
`q ↦ μ q ∈ ℤ` is locally constant, because its fibres are cosets of the open kernel. So it
takes finitely many values on `S`. All powers `p ^ n` lie in `S`, and their values `n · μ p`
are pairwise distinct unless `μ p = 0` additively.

`conjInf K g` is the open subgroup `K ∩ g K g⁻¹`, so `k ∈ conjInf K g` exactly when `k ∈ K` and
`g⁻¹ k g ∈ K` (`mem_conjInf`).

`exists_finset_shift`: if `P \ G` is compact and `μ` satisfies the hypothesis above for an open
subgroup `K`, then for every `g` the function `shift g` takes values in a finite set.
Compactness gives finitely many double cosets `P i (conjInf K g)` covering `G`
(`Induction.exists_finset_doubleCoset_cover`), and `shift g` is constant on each of them by
`shift_mul` and `shift_mul_mem`.

## Averages and fixed vectors

- `averageMap_map_of_equivariant`: a linear map that commutes with the action of a compact open
  subgroup `K` commutes with the `K`-averages `Compact.averageMap`, by `Compact.orbitMean_map`.
- `restrictFixed`: a linear map commuting with the action of `K` restricts to the `K`-fixed
  vectors (`coe_restrictFixed` evaluates it).

## Multipliers between twisted inductions

Section `Multiplier` assumes that `G` is a locally compact topological group.

- `evalAt χ B x` is evaluation at `x` as a linear map on the normalized induction of `B`, and
  `induced_ext` says that two of its elements with the same values are equal.
- `multiplier χ ψ₁ ψ₂ h₁ h₂ μ hμ H hH` is pointwise multiplication by a function `μ : G → ℂ`,
  from the normalized induction of `A ⊗ ψ₁` to that of `A ⊗ ψ₂`. Here `μ` satisfies
  `μ (u m x) ψ₁(m) = ψ₂(m) μ(x)` for `u ∈ U` and `m ∈ M`, and `μ` is right invariant under an
  open subgroup `H`. The product is again covariant on the left, and it is right invariant under
  `H` intersected with an open subgroup fixing the given function, so it is smooth.
  `eval_multiplier` records its values.
- `multiplier_equivariant`: a multiplier commutes with right translation by elements of `H`.

## Transport to a fixed space

Section `Transport` writes `ℓ = level T.P K (ν ∘ projection)`. The level of `u m x` is
`ν m + ℓ x` (`level_combine`). Fix `c` and `ψ` with `ψ m = c ^ ν(m) ψ₀(m)`.

- `forward` is multiplication by `c ^ ℓ`, from the induction of `A ⊗ ψ₀` to that of `A ⊗ ψ`,
  and `backward` is multiplication by `c ^ (-ℓ)` in the other direction. Both are multipliers,
  right invariant under `K` by `level_mul_mem`, so they commute with the action of `K`
  (`forward_equivariant`, `backward_equivariant`). The helper `val_zpow_neg_add_mul` is the
  identity of units used for `backward`.
- `transportEquiv` is the linear equivalence between the `K`-fixed vectors of the induction of
  `A ⊗ ψ` and those of `A ⊗ ψ₀` given by the restrictions of `backward` and `forward`. They
  are mutually inverse because `c ^ (-ℓ) c ^ ℓ = 1`.
- `shiftIndicator g n` is multiplication by the indicator function of the set where
  `shift g = n`. It maps the induction of `A ⊗ ψ₀` to itself. The function is left invariant
  under `P` by `shift_mul`, and right invariant under `conjInf K g` by `shift_mul_mem`.
- `backward_translate_forward`: if `shift g` takes values in a finite set `R`, then

      backward (g · forward f) = ∑_{n ∈ R} c ^ n · shiftIndicator g n (g · f).

  At `x` the left side is `c ^ (-ℓ x + ℓ (x g)) f(x g) = c ^ (shift g x) f(x g)`. On the right
  side, the indicator of `shift g = n` takes the value `1` at `x` for `n = shift g x`, which lies
  in `R`, and `0` for every other `n`. So the sum at `x` reduces to its term
  `n = shift g x`, which is `c ^ (shift g x) f(x g)`. That term may itself be `0` when
  `f(x g) = 0`.

`isLaurent_transport_compressedAction`: let `P \ G` be compact and `K` compact open, and let
`ψ i = c i ^ ν ψ₀` for a family `c : ι → ℂˣ`. For every `g` and every `K`-fixed vector `v` of
the induction of `A ⊗ ψ₀`, the family

    i ↦ transportEquiv_i (e_K (g · transportEquiv_i⁻¹ v))

is `IsLaurent c`. Here `e_K (g ·)` is `Jacquet.compressedAction` for the induction of
`A ⊗ ψ i`. The finite set `R` comes from `exists_finset_shift`. `backward` commutes with
`e_K` by `averageMap_map_of_equivariant`, and `backward_translate_forward` writes the family as
`∑_{n ∈ R} (c i) ^ n · w n`, where `w n` is the `K`-average of `shiftIndicator g n (g · v)`.
It does not depend on `i`. So `isLaurent_of_eq_sum` applies.

## Admissibility

`isAdmissible_normalizedInduction` assumes that `G` is a locally compact nonarchimedean group.
If `P \ G` is compact, the projection `P → M` is continuous, the character `χ` is trivial on
`P` and `A` is admissible, then the normalized induction of `A` is admissible. The inducing
representation of `P` is `δ^{1/2} ⊗ A` composed with the projection, and `δ^{1/2} ⊗ A` is
admissible by `isAdmissible_twist_iff`. The `K`-fixed vectors of the composite lie in the fixed
vectors of `δ^{1/2} ⊗ A` under the preimage of `K` in `M`, which is open, so they are finite
dimensional. Then `Induction.smoothInduced_isAdmissible_of_compactSpace` applies.

## Specialization

`exists_ne_zero_commuting_of_infinite` concerns two triples `T₁` and `T₂` of the same group
`G` with compact quotients `P₁ \ G` and `P₂ \ G`, characters `χ₁` and `χ₂`, representations
`A₁` and `A₂`, and families of twists `ψ₁ i = c i ^ ν₁ ψ₀₁` and `ψ₂ i = c i ^ ν₂ ψ₀₂` with
the same injective `c`. Here `ν₁` and `ν₂` satisfy the hypothesis `hν`. Write `X i` and `Y i`
for the normalized inductions of `A₁ ⊗ ψ₁ i` along `T₁` and of `A₂ ⊗ ψ₂ i` along `T₂`, and
assume that the `K`-fixed vectors of the inductions of `A₁ ⊗ ψ₀₁` and `A₂ ⊗ ψ₀₂` are finite
dimensional. Suppose that for infinitely many `i` some intertwiner `X i → Y i` is nonzero on a
`K`-fixed vector. Then for every `i` there is a nonzero linear map `X i ^ K → Y i ^ K` that
commutes with the operators `v ↦ e_K (g v)` for all `g ∈ G`.

The proof applies `LaurentFamily.exists_ne_zero_commuting_of_equiv` to the equivalences
`transportEquiv` for both families. The Laurent hypothesis is
`isLaurent_transport_compressedAction`. An intertwiner nonzero on a `K`-fixed vector restricts
by `fixedVectorsMap` to a nonzero map of `K`-fixed vectors. It commutes with the operators
`e_K g` by `Jacquet.compressedAction_natural`.

## Origin

This is the transport step of the specialization argument sketched in the Markdown of
`Langlands.Covering.KazhdanPatterson.KPOppositeFamilyInputStatements` for
`KPOppositeHeckeSpecializationStatement`. That argument replaces the use of characters in
J. Bernstein, P. Deligne and D. Kazhdan, *Trace Paley–Wiener theorem for reductive p-adic
groups*, J. Analyse Math. 47 (1986), Lemma 5.4(iii). The sketch restricts the induced
representations to a maximal compact subgroup, using the Iwasawa decomposition, to get spaces
independent of the parameter. The module instead multiplies by `c ^ ℓ`, where `ℓ` is the level
function on `G` defined from chosen representatives of the double cosets `P \ G / K`. This works
for every closed semidirect triple with compact quotient, and needs no Iwasawa decomposition. The
kernel condition `hν` makes `ℓ` satisfy `ℓ(p x) = ν(projection p) + ℓ(x)` for `p ∈ P` and
`ℓ(x k) = ℓ(x)` for `k ∈ K`. This left covariance turns the twist by `ψ₀` into the twist by `c ^ ν ψ₀`.
