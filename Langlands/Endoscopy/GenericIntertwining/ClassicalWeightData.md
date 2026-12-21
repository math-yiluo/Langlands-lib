# Classical weight data for Arthur's normalizing factors

This module computes the weight data `WeightData` of
[ArthurNormalizingFactor](ArthurNormalizingFactor.md) for a classical group read through a
Tits frame. The source is J. Arthur, *The endoscopic classification of representations:
orthogonal and symplectic groups*, AMS Colloquium Publications 61 (2013), §2.3, (2.3.2) and
(2.3.3), p. 80. There Arthur sets `ρ_{P'|P}` to be the adjoint representation of `ᴸM` on
`n̂_{P'} / (n̂_{P'} ∩ n̂_P)`, and the normalizing factor `r_{P'|P}(φ_λ)` is built from the
`L`- and `ε`-factors of its contragredient `ρ^∨_{P'|P} ∘ φ_λ`.

All declarations are in the namespace `ArthurNormalization`.

## Setting

A Tits frame `A : Frame k n K G` (module `Langlands.Endoscopy.Classical.TitsProduct`) reads
elements of `G` as square matrices `A.read g` over a splitting field `K`. In these coordinates
the diagonal torus has cocharacter lattice `Lattice n = Fin n → ℤ`: the value of `x` at
`t ∈ Kˣ` is `torus k K x t`, the diagonal matrix with entries `t^{exponent k x j}`. The positive
absolute coroots of `G` are `positive k n`. A Levi subgroup `M` is described by its
combinatorial datum `M̂ : Levi k n`. Its split central cocharacters `M̂.splitCenter` form the
lattice `X_*(A_M)` of the split centre `A_M` of `M` (see
[TitsLevi](../Classical/TitsLevi.md)).

## Dual weights

The coroots of `G` are the roots of the dual group `Ĝ`. `coroots k n` is the set of all of
them: the positive coroots and their negatives. A dual weight `β : Weight n` is the
restriction of such a root to the centre of the dual Levi subgroup `M̂`. It is determined by
its pairing with `X_*(A_M) ⊗ ℚ = a_M`. So the Library represents it by the functional
`restrict M̂ r : x ↦ r ⬝ x` on `M̂.splitCenter`, extended by zero off that lattice (module
`ClassicalWeightPath`). In these coordinates each root is a positive rational multiple of its
coroot, so the dot product `r ⬝ x` has the sign of `⟨α, x⟩` for the root `α` of `G` with
coroot `r`.

## Sign conventions

Conjugation by `torus k K y t` multiplies the matrix entry `(i, j)` by
`t^{exponent k y i - exponent k y j}`.

- `CentralIn A L x`: the torus values of `x` commute with every element of `L`, read through
  the frame. For a Levi subgroup `L ⊇ M` and `x ∈ X_*(A_M)` this says that `x` lies in
  `X_*(A_L)`.
- `NonnegativeOn A H y`: every nonzero entry `(i, j)` of an element of `H` has
  `exponent k y j ≤ exponent k y i`. Then the limit of `y(t) g y(t)⁻¹` as `t → 0` exists for every
  `g ∈ H`. So `H` lies in the parabolic subgroup `P_y` whose Lie algebra is the sum of the root
  spaces with `⟨α, y⟩ ≥ 0`, and `y` lies in the closed chamber of `H`.
- `PositiveOn A M̂ H r`: some `y ∈ M̂.splitCenter` with `NonnegativeOn A H y` has `r ⬝ y > 0`.

Let `H` be a parabolic subgroup with Levi factor `M`, and suppose `H ⊆ P_y` for some
`y ∈ X_*(A_M)`. Then the unipotent radical of `P_y` lies in that of `H`, so a root `α` with
`⟨α, y⟩ > 0` is a root of `n_H`. Conversely, a `y` in the open chamber of `H` has `P_y = H`,
and it pairs positively with every root of `n_H`. So for such an `H` the coroots positive on
`H` are the coroots of the roots of `n_H`. These are the roots of `Ĝ` in `n̂_H`.

## Weights of the dual nilradicals

- `nilradicalWeights A M̂ P` is the set of restrictions of the coroots positive on `P`: the
  weights of the centre of `M̂` on `n̂_P`.
- `leviWeights A M̂ L H`, for a root Levi subgroup `L` and a parabolic subgroup `H` of `L`
  with Levi factor `M`, keeps the coroots positive on `H` that are orthogonal to every
  `x ∈ M̂.splitCenter` with `CentralIn A L x`. Since `L` is the centralizer of `A_L`, these are
  the coroots of the roots of `n_H ∩ 𝔩`, and the set is that of the weights on `n̂_H ∩ 𝔩̂`.

Both are sets of weights, without multiplicities. The pair attached to a weight `β` covers the
whole `β`-weight space of the dual Lie algebra.

The weights of `ρ_{Q'|Q}` are those of `n̂_{Q'}` that are not weights of `n̂_Q`. The invariant
form on the dual Lie algebra pairs the `β`-weight space with the `-β`-weight space, so the
weights of `ρ^∨_{Q'|Q}` are their negatives. For a parabolic subgroup `P` with Levi factor
`M`, `β ↦ -β` carries the weights of `n̂_P` onto the nonzero weights that are not weights of
`n̂_P` (those of the opposite nilradical). So the weights of `ρ^∨_{Q'|Q}` are those of `n̂_Q`
that are not weights of `n̂_{Q'}`:
`nilradicalWeights A M̂ Q.P \ nilradicalWeights A M̂ Q'.P`.

## Exponents

For block characters `wt : ι → Lattice n`, `blockExponent wt β s = ∑_i s_i β(wt_i)`.

`ExponentsMatch A M̂ H q qF ϖ wt` ties these exponents to a block valuation
`H : M →* Multiplicative (ι → ℤ)` and its twisting characters
`unramifiedCharacter H q s : m ↦ q^{-∑_i s_i H(m)_i}`. It asks that each `wt i` lie in
`M̂.splitCenter`. It also asks that every `x ∈ M̂.splitCenter` have a value `m ∈ M` at the
uniformizer `ϖ`, read by the frame as `torus k K x ϖ`, at which the twisting character equals
`qF^{-∑_i s_i (wt_i ⬝ x)}` for every `s`.

The twisting character is then `m ↦ e^{⟨λ_s, H_M(m)⟩}` with
`λ_s = ∑_i s_i wt_i ∈ a_M^* ⊗ ℂ`, where `a_M^*` is identified with `a_M` by the dot product
and `H_M` is Harish-Chandra's map for the absolute value `qF^{-ord}`. Indeed at
`m = x(ϖ)` both sides are `qF^{-⟨λ_s, x⟩}`. The twist `φ_λ` of the parameter acts on the
`β`-weight space through `|·|^{⟨λ_s, β⟩}`, and `⟨λ_s, β⟩ = ∑_i s_i β(wt_i)` is
`blockExponent wt β s`.

## Frame weight data and (2.3.3)

`frameWeightData A M̂ wt pair cont : WeightData F E G (Weight n) ι` has weights
`leviWeights A M̂`, the given weight-space pairs `pair β` (with continuity `cont β`) and
exponents `blockExponent wt`. Whether `pair β` is the adjoint action of a given parameter on
the `β`-weight space is a property of the data and is not part of the definition.

`WeightPartition std M A M̂` says that the weights of `ρ^∨_{Q'|Q}` split along the separating
root Levi subgroups: for `Q, Q'` in `parabolicsWithLevi std M` and every
`f : Weight n → ℂ`,
\[
\prod_{L \in \mathrm{separatingLevis}(Q, Q')}\ \prod_{\beta \in \mathrm{leviWeights}(L,\, Q \cap L)} f(\beta)
= \prod_{\beta \in \mathrm{wts}(\hat n_Q) \setminus \mathrm{wts}(\hat n_{Q'})} f(\beta).
\]
Mathematically, `n̂_Q / (n̂_Q ∩ n̂_{Q'})` is the direct sum of the `n̂_{Q ∩ L} ∩ 𝔩̂` over the
separating `L`, and distinct separating `L` carry disjoint sets of weights. The module defines
the predicate and does not prove it for any group.

`normalizingFactor_frameWeightData`: under `WeightPartition`, for `Q, Q'` in
`parabolicsWithLevi std M`,
\[
\mathrm{normalizingFactor}(\mathrm{std}, M, C, \mathrm{frameWeightData}, \lambda, Q, Q')
= \prod_{\beta \in \mathrm{wts}(\hat n_Q) \setminus \mathrm{wts}(\hat n_{Q'})}
\mathrm{rankOneFactor}(C, \mathrm{pair}\,\beta, \mathrm{cont}\,\beta, \mathrm{blockExponent}(wt, \beta, \lambda)).
\]
This is Arthur's (2.3.3) for `r_{Q'|Q}(φ_λ)`, as a product over the weights of `ρ^∨_{Q'|Q}`.
The proof applies `WeightPartition` to
`f β = rankOneFactor C (pair β) (cont β) (blockExponent wt β λ)`: by definition,
`normalizingFactor` is the product over the separating `L` of `leviFactor`, which is the product
of `f` over `leviWeights A M̂ L (Q.P ⊓ L)`.

## Transport by signed permutations

A Weyl element of a classical group acts on `Lattice n` through a signed permutation
`a : Signed n` (`a.act`). It carries the dual weights of one Levi subgroup to those of a
conjugate Levi subgroup.

- `weightTransport a : Weight n ≃ Weight n` is `β ↦ β ∘ a⁻¹`, with inverse `β ↦ β ∘ a`. The
  proofs of the two inverse laws use `Signed.inverse_act_act` and `Signed.act_inverse_act`.
- `weightTransport_restrict`: if `a` carries `M̂.splitCenter` onto `M̂'.splitCenter`
  (`a.act y ∈ M̂'.splitCenter ↔ y ∈ M̂.splitCenter` for all `y`), then
  `weightTransport a (restrict M̂ r) = restrict M̂' (a.act r)`. The proof compares the two
  functionals at `y`. The membership conditions agree by the hypothesis at `a⁻¹ y`, and the
  values agree because signed permutations preserve the dot product
  (`Signed.dotProduct_act`), so `a r ⬝ y = r ⬝ a⁻¹ y`.
- `blockExponent_weightTransport`: `blockExponent (a ∘ wt) (weightTransport a β) s =
  blockExponent wt β s`, since `(weightTransport a β) (a (wt i)) = β (wt i)`. The proof unfolds
  the definitions and simplifies with `Signed.inverse_act_act`.

[FrameWeightTransportStatement](FrameWeightTransportStatement.md) states that a Tits lift
transports the weights and the block characters of the frame weight data in this way.
