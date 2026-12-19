# Averaging a cocharacter over a torus automorphism compatible with an automorphism of `G`

Module `Langlands.GroupScheme.Absolute.AveragedCocharacterWeights`, namespace
`Langlands.GroupScheme`.

## Setting

`k` is a field, `T` a commutative group scheme over `k` that is a split torus
(`IsSplitTorus T.toGrp`), `G` an affine group scheme of locally finite type over `k`, and
`j : T.toGrp ⟶ G` a homomorphism. The Lie algebra of `G` is `Additive (lieKernel G k)`, a
finite-dimensional `k`-vector space (`Lie.finiteDimensional_lieKernel`), and for a homomorphism
`σ : G ⟶ G` its differential is `Lie.targetMapLinear σ k`. Weight spaces are `weightSpace j χ`
for a character `χ` of `T`, and `weightSpace (CommGroupScheme.groupHom ν ≫ j) (Gm.powerHom _ n)`
is the weight-`n` space of `𝔾_m` acting through a cocharacter `ν`.

## Declarations

- `mem_of_injective_of_apply_mem` — linear algebra: if `D` is an injective linear endomorphism of
  a finite-dimensional space `V` with `D(W) ⊆ W` for a subspace `W`, then `D X ∈ W` implies
  `X ∈ W`. (The restriction of `D` to `W` is injective, hence surjective.)
- `targetMapLinear_mem_weightSpace_inv_comp` — if `σ : G ⟶ G` and an automorphism `β` of `T`
  satisfy `β ≫ j = j ≫ σ`, the differential of `σ` maps `weightSpace j ψ` into
  `weightSpace j (inv β ≫ ψ)`. In formulas: `Ad(j(t)) dσ(X) = dσ(Ad(j(β⁻¹ t)) X) =
  ψ(β⁻¹ t) dσ(X)`.
- `latticePairing_iterate_comp_inv` — `⟨χ, ν ≫ β⁻ⁱ⟩ = ⟨β⁻ⁱ ≫ χ, ν⟩` for the `i`-th iterates of
  `ν ↦ ν ≫ inv β` and `χ ↦ inv β ≫ χ`.
- `exists_cocharacter_weightSpace_stable` — **main result.** Let `T` be a split torus,
  `j : T ⟶ G`, `σ` an automorphism of `G` (`[IsIso σ]`) and `β` an automorphism of `T`
  (`[IsIso β]`) with `β ≫ j = j ≫ σ`. For every cocharacter `ν` of `T` there is a cocharacter
  `μ` such that
  1. the differential of `σ` maps every weight space of `𝔾_m` acting through `μ ≫ j` into itself;
  2. every subspace `𝔟` of the Lie algebra with `dσ(𝔟) ⊆ 𝔟` that contains the weight-`n` spaces
     of `ν ≫ j` for all `n ≥ 0` also contains the weight-zero space of `μ ≫ j`.

## Proof of `exists_cocharacter_weightSpace_stable`

Write `D = dσ`, injective because `σ` is an isomorphism, and `f(χ) = inv β ≫ χ` on characters.

1. By `targetMapLinear_mem_weightSpace_inv_comp`, `D` maps the weight space of `χ` into that of
   `f(χ)`; as `D` is injective, `f` maps the weight support
   `S = {χ | weightSpace j χ ≠ ⊥}`, a finite set (`IsSplitTorus.finite_weightSupport`), into
   itself. As `f` is injective, it permutes `S`; let `N > 0` be the order of this permutation,
   so `f^N(χ) = χ` for `χ ∈ S`.
2. Put `μ = ∑_{i < N} ν ≫ β⁻ⁱ`. By `latticePairing_iterate_comp_inv`,
   `⟨χ, μ⟩ = ∑_{i < N} ⟨fⁱ(χ), ν⟩`, and for `χ ∈ S` the periodicity gives
   `⟨f(χ), μ⟩ = ⟨χ, μ⟩`.
3. The weight-`n` space of `μ ≫ j` is the sum of the weight spaces of the characters `χ` with
   `⟨χ, μ⟩ = n` (`weightSpace_cocharacter_eq_iSup`). `D` maps each such summand with `χ ∈ S` into
   the summand of `f(χ)`, which has the same pairing; the summands with `χ ∉ S` are zero. This is
   part 1.
4. For part 2, let `X` lie in the weight space of `χ` with `⟨χ, μ⟩ = 0`. A sum of `N > 0`
   integers equal to `0` has a nonnegative term, so `⟨fⁱ(χ), ν⟩ ≥ 0` for some `i < N`. Then
   `Dⁱ X` lies in the weight space of `fⁱ(χ)`, which is contained in the weight-`⟨fⁱ(χ), ν⟩`
   space of `ν ≫ j` (`weightSpace_le_weightSpace_cocharacter`), hence in `𝔟`. Applying
   `mem_of_injective_of_apply_mem` `i` times gives `X ∈ 𝔟`.

## Origin

R. Steinberg, *Endomorphisms of linear algebraic groups*, Mem. Amer. Math. Soc. 80 (1968),
proof of Lemma 7.3 (printed p. 50), remarks that an automorphism fixing a maximal torus permutes
the roots in orbits. The averaged cocharacter `μ` turns this into a statement about weights: its
pairings are constant on these orbits. The averaging itself is not in that source.
