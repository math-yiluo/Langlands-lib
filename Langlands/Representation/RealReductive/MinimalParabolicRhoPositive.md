# Positivity of `ρ` on the coroots of a minimal parabolic pair

Module `Langlands.Representation.RealReductive.MinimalParabolicRhoPositive`, namespace
`Langlands.RealReductive`. It fixes a linear real reductive group `R : RealReductiveGroup 𝔸 G`
(module `Langlands.Representation.RealReductive.Basic`) with positive involution `X ↦ X† =
R.dagger X`, and a parabolic pair `P : ParabolicPair R` with split part `𝔞 = P.splitPart`,
restricted root spaces `𝔤_α = P.rootSpace α`, positive roots `P.positiveRoots` (the roots
positive at the regular element `H₀ = P.regularElement`), half sum
`ρ = P.rho = ½ Σ_{α > 0} (dim 𝔤_α) α` and trace form `B(X, Y) = traceForm X Y = Tr_{𝔸/ℝ}(L_{XY})`
(module `Langlands.Representation.RealReductive.Parabolic`). A trace dual of a linear form `α`
on `𝔞` is an `H ∈ 𝔞` with `B(H, H') = α(H')` for all `H' ∈ 𝔞` (`P.IsTraceDual α H`).

The main result is

- `ParabolicPair.rho_pos_of_isTraceDual (hP : P.IsMinimal) (hα : α ∈ P.positiveRoots)
  (hH : P.IsTraceDual α H) : 0 < P.rho H`:

if every `†`-fixed `X ∈ 𝔤` that commutes with `𝔞` lies in `𝔞` (`ParabolicPair.IsMinimal`,
module
`Langlands.Representation.RealReductive.AlgebraicMinimalPrincipalSeriesSubrepresentationStatement`),
then `ρ(H_α) > 0` for the trace dual `H_α` of every positive restricted root `α`. Since `H_α` is
a positive multiple of the coroot `α^∨`, this says `⟨ρ, α^∨⟩ > 0`. This is
a standard fact on restricted roots; the proof below is self-contained and uses neither the
Weyl group nor the classification of root systems.

## Commutator operators and the trace form

- `adOp X : Module.End ℝ 𝔸`, the operator `Y ↦ X Y - Y X` (`adOp_apply`), with
  `adOp_commutator`: `ad (X Y - Y X) = ad X ∘ ad Y - ad Y ∘ ad X`, and `adOp_smul`.
- `traceForm_mul_left`: `B(X Y, Z) = B(X, Y Z)`; with the symmetry `traceForm_comm` of
  `Langlands.Representation.RealReductive.Levi` this gives `traceForm_add_right`,
  `traceForm_sub_right`, `traceForm_smul_right` and the invariance
  `traceForm_commutator_left`: `B([X, Y], Z) = B(X, [Y, Z])`, where `[X, Y] = X Y - Y X`.

## Root spaces

- `mem_rootSpace`: `X ∈ 𝔤_α` if and only if `X ∈ 𝔤` and `H X - X H = α(H) X` for all `H ∈ 𝔞`.
- `iSupIndep_rootSpace`: the root spaces of distinct forms are independent (they are joint
  eigenspaces of the commuting operators `ad H`, `H ∈ 𝔞`, by `commute_adOp_split`); hence
  `finite_rootSpace_ne_bot` (only finitely many `𝔤_α` are nonzero) and `positiveRoots_finite`.
- `dagger_mem_rootSpace`: `X ∈ 𝔤_α ⇒ X† ∈ 𝔤_{-α}`, since `†` fixes `𝔞` and reverses products;
  so `rootSpace_neg_ne_bot` and `isRoot_neg` (`-α` is a root with `α`).
- `lie_mem_rootSpace`: `X ∈ 𝔤_α`, `Y ∈ 𝔤_β ⇒ X Y - Y X ∈ 𝔤_{α+β}`.
- `isRoot_apply_regularElement_ne_zero`: a root does not vanish at `H₀`. If `α(H₀) = 0`, a
  nonzero `X ∈ 𝔤_α` commutes with `H₀`, hence (by the defining property `regular_spec` of `H₀`)
  with all of `𝔞`, so `α = 0`.

## Trace duals of roots

- By positivity of `†` (`R.dagger_isPositive`), `traceForm_dagger_self_pos` gives
  `B(X†, X) > 0` for `X ≠ 0`. On the split part, `traceForm_self_pos_of_mem` in
  `SplitTracePositivity` gives `B(H, H) > 0` for `0 ≠ H ∈ 𝔞`.
- `commutator_dagger_mem_splitPart (hP : P.IsMinimal)`: for `X ∈ 𝔤_α`, the element
  `Z = X X† - X† X` lies in `𝔤_0 = 𝔤_{α + (-α)}`, so it commutes with `𝔞`, and `Z† = Z`; by
  maximality `Z ∈ 𝔞`.
- `traceForm_commutator_dagger`: `B(Z, H) = B(X, X† H - H X†) = α(H) B(X, X†)` for `H ∈ 𝔞`, by
  invariance and `X† ∈ 𝔤_{-α}`.
- `exists_isTraceDual (hP : P.IsMinimal) (hα : P.IsRoot α)`: for `0 ≠ X ∈ 𝔤_α` the number
  `c = B(X, X†)` is positive and `c⁻¹ Z` is a trace dual of `α`.
- `IsTraceDual.unique`: a form has at most one trace dual, since `B` is positive definite on
  `𝔞`; `IsTraceDual.add`: trace duals add.

## The trace argument

- `rho_apply`: `ρ(H) = ½ Σ_{β ∈ Φ⁺} (dim 𝔤_β) β(H)`, a finite sum over the positive roots `Φ⁺`.
- `trace_adOp_restrict_rootSpace`: for `Z ∈ 𝔞`, `ad Z` acts on `𝔤_β` by the scalar `β(Z)`, so
  its trace there is `(dim 𝔤_β) β(Z)`.
- `adOp_mapsTo_biSup_rootSpace`: if `X ∈ 𝔤_γ` and a finite set `s` of forms contains `γ + β`
  whenever `β ∈ s` and `𝔤_{γ+β} ≠ 0`, then `ad X` preserves `⨆_{β ∈ s} 𝔤_β`.
- `rho_pos_of_isSimpleRoot (hP : P.IsMinimal)
  (hα : RealReductiveGroup.IsSimpleRoot P.positiveRoots α) (hH : P.IsTraceDual α H)`:
  `ρ(H) > 0` for a simple root `α`, that is a positive root that is not the sum of two positive
  roots (`RealReductiveGroup.IsSimpleRoot`, module
  `Langlands.Representation.RealReductive.HarishChandraParameter`). Proof: take
  `0 ≠ X ∈ 𝔤_α`, `c = B(X, X†) > 0` and `Z = X X† - X† X ∈ 𝔞`; then `H = c⁻¹ Z` by uniqueness, and
  `α(Z) = B(Z, Z)/c > 0` (`Z ≠ 0` because `α ≠ 0`). Let `S₁` be the set of positive roots that
  are not real multiples of `α`, and `V = ⨁_{β ∈ S₁} 𝔤_β`.
  - `ad X` maps `𝔤_β` into `𝔤_{α+β}`, and for `β ∈ S₁` the form `α + β` is positive at `H₀`
    and not a multiple of `α`; so `V` is `ad X`-stable.
  - `ad X†` maps `𝔤_β` into `𝔤_{β-α}`. For `β ∈ S₁` with `𝔤_{β-α} ≠ 0`, `β - α` is a root
    that is not a multiple of `α`. It is positive: otherwise `α - β` is a positive root and
    `α = β + (α - β)` contradicts simplicity. So `V` is `ad X†`-stable.
  - Hence `ad Z = ad X ad X† - ad X† ad X` restricted to `V` is a commutator of endomorphisms
    of `V` and has trace zero; by the independence of root spaces this trace is
    `Σ_{β ∈ S₁} (dim 𝔤_β) β(Z)` (Mathlib's `LinearMap.trace_eq_sum_trace_restrict_of_eq_biSup`).
  - The remaining positive roots are the multiples `β = t α`, necessarily with `t > 0`; their
    terms `(dim 𝔤_β) t α(Z)` are nonnegative and the term `β = α` is positive. So
    `2 ρ(Z) = Σ_{β ∈ Φ⁺} (dim 𝔤_β) β(Z) > 0` and `ρ(H) = c⁻¹ ρ(Z) > 0`.
- `rho_pos_of_isTraceDual`: by strong induction on the number of positive roots `δ` with
  `δ(H₀) < α(H₀)`. A simple root is the previous case. Otherwise `α = β + γ` with `β`, `γ`
  positive; both take smaller values at `H₀`, so they have fewer positive roots below them. With
  trace duals `H_β`, `H_γ` (`exists_isTraceDual`), `H = H_β + H_γ` by `IsTraceDual.add` and
  uniqueness, and `ρ(H) = ρ(H_β) + ρ(H_γ) > 0`.
