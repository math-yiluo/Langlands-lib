# Constant terms along standard block parabolic subgroups on a cover

Module `Langlands.Covering.GenuineBlockConstantTerm`, namespace
`Langlands.Covering.GenuineAutomorphic`.

## Setting

`p : E →* GL_r(𝔸_K)` is a cover of the adelic general linear group of a number field `K`, `s` lifts
the rational points `GL_r(K)`, and `U : UnipotentLiftFamily p s` gives, for every `h : a + b = r`, a
lift `U.lift h` of the adelic unipotent radical `N_{(a,b)}(𝔸_K)` of the standard maximal block
parabolic subgroup of shape `(a, b)`. `blockUnipotentAverage (U.lift h) φ` is the average of
`φ : E → ℂ` along this lifted radical over the compact quotient `N_{(a,b)}(K) \ N_{(a,b)}(𝔸_K)`
(module `Langlands.Covering.GenuineConstantTerms`). The Borel constant term
`borelConstantTerm U φ` (module `Langlands.Covering.GenuineBorelConstantTerm`) folds these averages
over `k = 0, 1, …, r - 1`, step `k` averaging along the lift `U.lift (Nat.sub_add_cancel _)` of the
radical of shape `(r - k, k)`.

A block shape `B : BlockShape r` has the set of cuts `B.cuts : Finset (Fin (r - 1))`; the cut `i`
is the interior boundary at position `i + 1` (module
`Langlands.Representation.Geometric.BlockShapeCuts`).

## Definitions

- `IsCutStep B k` (for `k : ℕ`): there is `i ∈ B.cuts` with `i + 1 + k = r`, so the step `k` of
  the fold averages along the radical of the shape `(r - k, k)` and `r - k` is an interior boundary
  of `B`. It is decidable.
- `blockConstantTerm U B φ`: the fold over `List.finRange r` that defines `borelConstantTerm`, in
  which the step `k` applies `blockUnipotentAverage (U.lift (Nat.sub_add_cancel k.isLt.le))` when
  `IsCutStep B k` holds and is the identity otherwise. So the averages along the radicals of the
  shapes `(a, r - a)` are applied for the interior boundaries `a` of `B`, in decreasing order of
  `a`.

## Mathematical origin

For a standard parabolic subgroup `P = M_P N_P` of `GL_r`, the constant term of an automorphic
form `φ` along `P` is `φ_P(g) = ∫_{N_P(K) \ N_P(𝔸_K)} φ(n g) dn` with the Haar probability measure
(Mœglin–Waldspurger, *Spectral decomposition and Eisenstein series*, I.2.6). For the block
parabolic subgroup of shape `B`, `N_P` consists of the entries `(i, j)` with `i < a ≤ j` for some
interior boundary `a` of `B`, and it is the product of the radicals of the maximal shapes
`(a, r - a)` over these boundaries. When the lifts `U.lift` are restrictions of a continuous
homomorphic lift of the upper unitriangular group and `φ` is continuous and left invariant under
the lifted rational unipotent elements, Fubini's theorem writes the integral over
`N_P(K) \ N_P(𝔸_K)` as the iterated averages of `blockConstantTerm`; this is how the fold
`borelConstantTerm` arises for the Borel subgroup. This module does not prove that identification:
`blockConstantTerm` is defined for every lift family and every function, and the module proves only
the two facts below.

## Results

- `blockUnipotentAverage_step_zero`: for `k : Fin r` with `k = 0`, the step `k` averages along the
  trivial radical of shape `(r, 0)` and is the identity:
  `blockUnipotentAverage (U.lift (Nat.sub_add_cancel k.isLt.le)) φ = φ`. Proof: the matrix lift of
  an `r × 0` matrix is `0`, so the integrand is constant and the probability measure gives `φ`.
- `isCutStep_singletons_iff`: for the shape `BlockShape.singletons r` of `r` blocks of size one,
  `IsCutStep _ k ↔ k ≠ 0` for `k : Fin r`. Its cuts are all of `Fin (r - 1)` (by `cuts_card` and
  `singletons_length`), and `i + 1 + k = r` has a solution `i < r - 1` exactly when `0 < k`.
- `blockConstantTerm_singletons`: `blockConstantTerm U (BlockShape.singletons r) φ =
  borelConstantTerm U φ`. The two folds agree step by step: for `k ≠ 0` both average, and for
  `k = 0` the Borel step is the identity by `blockUnipotentAverage_step_zero`.
- `blockConstantTerm_of_cuts_eq_empty`: if `B.cuts = ∅` then `blockConstantTerm U B φ = φ`, since
  no step is a cut step (induction on the list). The shape without cuts represents the whole group:
  it has one block when `r > 0` and no blocks when `r = 0`.
