# Reduction of `H¹(Γ, u)` to the finite levels

Source: T. Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of Math. 184
(2016), 559–632 (source id `kaletha-rigid-inner-forms-2016`), proof of Theorem 3.1, which uses
`H¹(Γ, u) = lim H¹(Γ, u_{E/F,n})` for the profinite group `u = lim u_{E/F,n}` (compare
Neukirch–Schmidt–Wingberg, *Cohomology of Number Fields*, Corollary 2.7.6). This file proves the
part of that identification needed for the vanishing of `H¹(Γ, u)`: a continuous crossed
homomorphism into `u(K)` is principal when its images in the finite levels are. The proof is a
compactness argument in the product of the finite levels and does not use the general limit
theorem.

Notation, from `Langlands.Endoscopy.Rigid.Gerbe`: `Γ = K ≃ₐ[F] K`, a level `i = (N, n)` is an
open normal subgroup `N` with an order `n ≥ 1`, `LevelU i` is the finite level `u_{E/F,n}(K)`
(`E = K^N`) with the discrete topology, `transitionU h : LevelU j → LevelU i` is the transition
map for `h : i ≤ j`, `U F K` is the subgroup of compatible families in `∏_i LevelU i`, and
`levelProj i : U F K → LevelU i` is the projection. The finiteness of the levels, the
composition of transition maps (`transitionU_comp`, `transitionU_self`) and the common
refinement of two levels (`Level.commonRefinement`) are taken from
`Langlands.Endoscopy.Rigid.LevelTransition`.

## Statements

- `Level.nonempty`: there is a level, `(Γ, 1)`.
- `exists_eq_inv_mul_smul_of_levels` (assuming `IsGalois F K`): let `c : Γ → U F K` be any map
  such that for every level `i` there is `y ∈ LevelU i` with `levelProj i (c σ) = y⁻¹ * σ • y`
  for all `σ`. Then there is `x ∈ U F K` with `c σ = x⁻¹ * σ • x` for all `σ`.
- `exists_eq_inv_mul_smul_of_transition` (assuming `IsGalois F K`): suppose every level `i` has
  a level `j` with `h : i ≤ j` such that for every locally constant `z : Γ → LevelU j` with
  `z (σ * τ) = z σ * σ • z τ` there is `y ∈ LevelU i` with `transitionU h (z σ) = y⁻¹ * σ • y`
  for all `σ`. Then every continuous `c : Γ → U F K` with `c (σ * τ) = c σ * σ • c τ` has the
  form `c σ = x⁻¹ * σ • x` for some `x ∈ U F K`.

## Proofs

`exists_eq_inv_mul_smul_of_levels`: for each level `k` let `D k` be the set of families
`x ∈ ∏_i LevelU i` with `levelProj k (c σ) = (x k)⁻¹ * σ • x k` for all `σ` and
`x l = transitionU h (x k)` for all `h : l ≤ k`. The product is compact (each level is finite),
and each `D k` is closed: it is the preimage under the projection to the discrete factor
`LevelU k` of a set, intersected with equalisers of continuous maps into discrete spaces. `D k`
is nonempty: from the given `y` at `k`, the family `l ↦ transitionU h y` for `h : l ≤ k`
(and `1` at the other levels) lies in it, using `transitionU_self`. For `k ≤ k'` one has
`D k' ⊆ D k`, using the compatibility of `c σ ∈ U F K`, the equivariance `transitionU_smul` of the
transition maps and `transitionU_comp`. Since any two levels lie below their common refinement,
the family `D` is directed, so by
`IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed` there is `x` in every `D k`.
This `x` is compatible, hence an element of `U F K`, and it trivializes `c` at every level, hence
in `U F K`.

`exists_eq_inv_mul_smul_of_transition`: for a level `i` take `j` and `h` from the hypothesis.
The composite `σ ↦ levelProj j (c σ)` is continuous into the discrete group `LevelU j`, hence
locally constant, and it is a cocycle since `levelProj j` is a homomorphism; the hypothesis gives
`y` with `transitionU h (levelProj j (c σ)) = y⁻¹ * σ • y`, and the left side is
`levelProj i (c σ)` because `c σ` is compatible. Then `exists_eq_inv_mul_smul_of_levels`
applies.
