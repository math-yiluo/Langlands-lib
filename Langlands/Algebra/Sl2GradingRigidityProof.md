# Proof of the rigidity of `sl₂`-adapted integer gradings

Module `Langlands.Algebra.Sl2GradingRigidityProof`. It proves
`Langlands.Algebra.Sl2GradingRigidityStatement` (module `Langlands.Algebra.Sl2GradingRigidity`)
as the theorem `Langlands.Algebra.sl2GradingRigidity`.

Throughout, `A` and `B` satisfy `IsSl2Grading A h e f M` and `IsSl2Grading B h e f M`,
`e f - f e = h` holds, and `hM` says that `1, …, M` are nonzero in `K`. All results are in the
namespace `Langlands.Algebra.IsSl2Grading`.

## Elementary facts about one grading

- `reverse`: `n ↦ A (-n)` is adapted to `-h, f, e`. This exchanges the roles of `e` and `f`, so
  each statement about `e` gives the matching statement about `f`.
- `pow_raise_mem`, `pow_lower_mem`: `e^r` maps `A n` into `A (n + 2r)` and `f^r` maps it into
  `A (n − 2r)`.
- `raise_pow_lower`: if `x ∈ A n` and `e x = 0`, then
  `e (f^{j+1} x) = ((j + 1)(n − j)) • f^j x`. The proof is by induction on `j` from
  `e f − f e = h` and the action of `h` on `A (n − 2(j+1))`. This is the computation of
  Humphreys, *Introduction to Lie Algebras and Representation Theory*, §7.2, Lemma (c), before
  the division by `i`, so it holds in every characteristic.

## No negative vectors killed by `e`

`eq_zero_of_raise_eq_zero`: if `c < 0`, `x ∈ A c` and `e x = 0`, then `x = 0`.

Suppose `x ≠ 0`. Then `|c| ≤ M`, and `f^{M+1} x = 0` because its degree is below `−M`. Let `j` be
the last index with `f^j x ≠ 0`, so that `f^{j+1} x = 0`; its degree satisfies `c − 2j ≥ −M`.
By `raise_pow_lower`, `0 = (j + 1)(c − j) f^j x`. Here `1 ≤ j + 1 ≤ M` and
`1 ≤ j − c ≤ M`, so `hM` makes both factors nonzero. Hence `f^j x = 0`, a contradiction.

`eq_zero_of_lower_eq_zero` is the mirror statement for `f` and positive degrees, obtained from
`reverse`. By induction on the exponent:

- `eq_zero_of_pow_raise_eq_zero` makes `e^a` injective on `A c` when `c + 2a < 2`, that is,
  when all the intermediate degrees `c, c + 2, …, c + 2(a − 1)` are negative;
- `eq_zero_of_pow_lower_eq_zero` makes `f^b` injective on `A c` when `c − 2b > −2`.

## Components with respect to a second grading

Write a vector as a finite sum `∑ⱼ w j` with `w j ∈ B j`, a finitely supported `w : ℤ →₀ V`.
Independence of the `B j` gives the following.

- `component_eq_zero_of_pow_raise`: if `e^a` kills the sum, then `w j = 0` whenever
  `j + 2a < 2`. Apply independence to the components `e^a (w j) ∈ B (j + 2a)`, then
  `eq_zero_of_pow_raise_eq_zero`.
- `component_eq_zero_of_pow_lower`: the same for `f^b` and `j − 2b > −2`.
- `component_eq_zero_of_cartan`: if `h` acts on the sum by a scalar `μ`, then `w j = 0` whenever
  `(j : K) ≠ μ`. Apply independence to the components `(j − μ) • w j`.

`lt_sub_of_cast_eq`: two integers `j < i` with the same image in `K` satisfy `i − j > M`, since
`i − j` is a positive integer that is zero in `K`.

## Rigidity

`le_of_isSl2Grading` proves `A i ≤ B i`. Let `v ∈ A i`. If `|i| > M`, then `v = 0`. Otherwise
decompose `v` along `B` and take a component `w j` with `j ≠ i`.

- If `(j : K) ≠ (i : K)`, then `w j = 0` by `component_eq_zero_of_cartan`, because `h` acts on
  `v` by `i`.
- If `(j : K) = (i : K)` and `j < i`, then `i − j > M` by `lt_sub_of_cast_eq`. With
  `d = M − i`, the power `e^{⌊d/2⌋+1}` kills `v`, because it moves `v` above degree `M`.
  The degree bound gives `j + 2(⌊d/2⌋ + 1) < 2`, so `component_eq_zero_of_pow_raise`
  gives `w j = 0`.
- If `(j : K) = (i : K)` and `j > i`, the same argument with `f` and
  `component_eq_zero_of_pow_lower` gives `w j = 0`.

Hence `v = w i ∈ B i`. `eq_of_isSl2Grading` applies this in both directions.
`sl2GradingRigidity` is `eq_of_isSl2Grading` with the statement's hypotheses.

## A further consequence

`eq_zero_of_raise_eq_zero_of_cartan` is not used by the theorem. Let `c < 0` and suppose
`1, …, M − c` are nonzero in `K`. If `e z = 0` and `h z = c • z`, then `z = 0`. Decompose `z`
along `A`.

- Components of negative degree vanish by `component_eq_zero_of_pow_raise` with `a = 1`.
- A component of degree `j ≥ 0` with `|j| ≤ M` vanishes by `component_eq_zero_of_cartan`, since
  `j − c` is a positive integer at most `M − c`, so `(j : K) ≠ (c : K)`.
- Components with `|j| > M` are zero by `bounded`.
