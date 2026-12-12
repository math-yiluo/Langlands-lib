# Exponential growth of matrix coefficients on the positive chamber

This module proves that for an irreducible admissible Harish-Chandra module of a
Hilbert representation `π` of a real reductive group of inner type, the matrix
coefficients `H ↦ ⟨x, π(exp H) w⟩` grow at most like `e^{η(H)}` on the closed
positive chamber of a parabolic pair `P₀`, for one real linear form `η` on the
split part `𝔞` that works for all vectors `x` and all Harish-Chandra vectors `w`.
Minimality of `P₀` is not used.

## Growth along the split part

* `exists_nhds_norm_action_le`: since the action map `G × V → V` is jointly
  continuous, there is a neighbourhood `U` of `1` and `M ≥ 1` with
  `‖π(g)‖ ≤ M` for `g ∈ U`.
* `splitPartExp_nsmul`: `exp(n H) = (exp H)ⁿ` on `𝔞`.
* `splitCoordinates P₀`: the coordinates of `𝔞` in its standard basis
  (`Module.finBasis`), with the sup norm on `ℝⁿ`.
* `exists_norm_action_splitPartExp_le`: there are `A > 0` and `B ≥ 0` with
  `‖π(exp H)‖ ≤ A e^{B ‖H‖}`, `‖H‖` the sup norm of the coordinates. Proof: a
  ball of radius `r` around `0` in coordinates is mapped into `U` by `exp`; for
  `n = ⌊‖H‖ / r⌋ + 1`, `H / n` lies in that ball, so
  `‖π(exp H)‖ = ‖π(exp(H / n))ⁿ‖ ≤ Mⁿ ≤ M e^{(log M / r) ‖H‖}`.

## The common kernel of the positive roots

* `rootSum P₀`: the sum of the positive roots of `P₀`; `rootSum_nonneg` gives
  `rootSum P₀ H ≥ 0` on the closed positive chamber.
* `exists_abs_le_rootSum` (cone inequality): a linear form `ℓ` on `𝔞` vanishing
  on the common kernel of the positive roots satisfies `|ℓ(H)| ≤ C ρ_Σ(H)` on the
  closed positive chamber, `ρ_Σ = rootSum P₀`. Proof: `ℓ` is a linear combination
  `Σ c_α α` of the positive roots (`mem_span_of_iInf_ker_le_ker`), and
  `0 ≤ α(H) ≤ ρ_Σ(H)` on the chamber; take `C = Σ |c_α|`.
* `rootKernel P₀`: the common kernel of the positive roots, with
  `mem_rootKernel`.
* `commute_of_rootKernel`: an element `T` of the common kernel commutes with
  all of `𝔤`. Every element of `𝔤` is a sum of root-space components
  (`iSup_rootSpace_eq_lieAlgebra`); for a root `α`, either `α` or `-α` is
  positive, so `α(T) = 0`, and `[T, Z] = α(T) Z = 0` on `𝔤_α`; on `𝔤_0`
  the bracket is `0` as well.
* `mem_lieSplitComponent_of_rootKernel`: hence `T` lies in the split component
  of the centre of `𝔤` (`mem_lieSplitComponent_iff_commute`, using that `T ∈ 𝔞`
  is fixed by the dagger).
* `toLie`, `toLie_add`, `toLie_smul`: elements of `𝔞` viewed in `𝔤`.

## Scalar action of the split centre

* `commute_compact_of_central`: if `exp(t T)` is central in `G` for every `t`,
  then `dπ(T)` commutes with `ρ(k)` for `k ∈ K`: differentiate
  `t ↦ π(exp(t T)) π(k) x = π(k) π(exp(t T)) x` at `t = 0`.
* `commute_lie_of_mem_center`: for `T` in the centre of `𝔤`, `dπ(T)` commutes
  with `dπ(Z)` for every `Z ∈ 𝔤_ℂ`.
* `exists_scalar_of_rootKernel`: in inner type, an element `T` of the common
  kernel acts on an irreducible admissible Harish-Chandra module by a scalar.
  The one-parameter group `exp(t T)` lies in the split component of `G`, which
  is central in inner type (`splitComponent_le_center`), so Schur's lemma for
  irreducible admissible `(𝔤, K)`-modules
  (`IsIrreducibleGKModule.exists_eq_algebraMap_of_commute`) applies.
* `action_exp_smul_eq_of_scalar`: if `dπ(T)` acts by the scalar `c` on the
  Harish-Chandra vectors, then `π(exp(t T)) w = e^{t c} w`. The function
  `s ↦ e^{-s c} π(exp(s T)) w` has derivative `0`, hence is constant.

## The bound

`exists_coefficient_bound`: in inner type, for an irreducible admissible
Harish-Chandra module of `π` and any parabolic pair `P₀` there are a linear form
`η` on `𝔞` and `A > 0` with

`|⟨x, π(exp H) w⟩| ≤ A ‖x‖ ‖w‖ e^{η(H)}`

for every vector `x`, every Harish-Chandra vector `w` and every `H` in the closed
positive chamber.

Proof. Choose a complement of the common kernel `𝔞_z` of the positive roots and
let `p` be the projection onto `𝔞_z`. By `exists_scalar_of_rootKernel`, each
`T ∈ 𝔞_z` acts by a scalar `λ(T)`, and `λ` is real linear (compare the actions on
one nonzero vector). Write `exp H = exp(H - p H) exp(p H)`. The second factor acts
on `w` by `e^{λ(p H)}`. Each coordinate of `H - p H` is a linear form vanishing on
`𝔞_z`, so by the cone inequality `‖H - p H‖ ≤ C ρ_Σ(H)` on the chamber, and the
growth along the split part bounds `‖π(exp(H - p H))‖ ≤ A e^{B C ρ_Σ(H)}`. Hence
the bound holds with `η = Re λ ∘ p + B C ρ_Σ`.

## Origin

This is the elementary growth estimate for the proof that an irreducible module
`X = 𝔫̄ X` cannot exist (see the module on the coefficient shift). The bound on
`‖π(exp H)‖` is the usual estimate for a continuous representation on a Banach
space. When the positive roots have a nonzero common kernel, the closed chamber
contains a line, and `e^{B ‖H‖}` is not bounded there by any `e^{η(H)}` with `η`
linear; the central part, on which the representation acts by a character, is
split off for this reason.
