# Exponentials of continuous families of local commutative group laws

The module `Langlands.Analysis.LocalGroupLawExponential` constructs the exponential of a
commutative local group law on a complex normed space `K` and shows that it depends
continuously on parameters. The parameters `q` range over a set `U` of a topological space
`P`; in the application `P` is a chart of the base of an abelian family and `μ q` is the group
law of the fibre over `q`, written in a chart of the total space near the zero section.

## Data and hypotheses

A family of laws is a function `μ : P → K → K → K`. Its *defect* is
`defect μ q a b = μ q a b - a - b`.

The structure `UniformLaw μ U r C` packages the quantitative hypotheses used by the
construction, on the closed ball of radius `r > 0`:

- `(q, a, b) ↦ μ q a b` is continuous on `U × B̄(0, r) × B̄(0, r)`;
- `0` is a right identity, `μ q` is commutative, and `μ q` is associative, whenever all
  arguments lie in `B̄(0, r)`;
- on each smaller ball `B̄(0, s)`, `s ≤ r`, the defect is Lipschitz with constant `C s`:
  `‖defect μ q a b - defect μ q a' b'‖ ≤ C s (‖a - a'‖ + ‖b - b'‖)`;
- `C ≥ 0` and `C r ≤ 1/8`.

No inverse map is assumed; the construction only uses identity, commutativity and
associativity.

## Construction

Let `Q = dbl μ q` be the doubling map `x ↦ μ q x x`. The approximants are
`approx μ q n v = Q^n (2^{-n} v)` and the exponential is their limit,
`localExp μ q v = limUnder atTop (fun n => approx μ q n v)`. The construction mirrors the
identity `exp v = (exp (2^{-n} v))^{2^n}` in a Lie group, together with `exp w ≈ w` for small
`w` in a chart centred at the identity. It is carried out directly with norm estimates and needs
no differential equation, only continuity of the laws and the Lipschitz bound below.

The estimates rest on the Lipschitz bound for the defect:

- `norm_iterate_dbl_sub_le`: if `C 2^n s ≤ 1/8` and `2^{n+1} s ≤ r`, then on the ball of
  radius `s` the iterates `Q^k`, `k ≤ n`, are Lipschitz with constant `2^k (1 + 2 C 2^k s)`.
  For `s = t / 2^n` this factor is `1 + 2 C t 2^{k-n}`, which equals `1 + 2 C t` for `k = n`.
  Since `C 2^k s ≤ 1/8`, `norm_iterate_dbl_sub_le'` bounds the constant by `(5/4) 2^k`; the
  scaled forms `norm_iterate_dbl_sub_le_scaled` and `norm_iterate_dbl_le_scaled` state this
  uniform bound on the ball of radius `t / 2^n` for `2 t ≤ r`;
- `norm_approx_succ_sub_le` / `le_geometric`: consecutive approximants differ by at most
  `C ‖v‖² (1/2)^n` for `‖v‖ ≤ r/4`, so the approximants form a Cauchy sequence
  (`tendsto_approx`), with the explicit error bound `norm_approx_sub_localExp_le`.

The space `K` must be complete from this point on.

## Results

For `q ∈ U`:

- `localExp_zero`: `localExp μ q 0 = 0`.
- `norm_localExp_sub_le`: `‖localExp μ q v - v‖ ≤ 2 C ‖v‖²` for `‖v‖ ≤ r/4`, and
  `norm_localExp_le`: `‖localExp μ q v‖ ≤ (5/4) ‖v‖`, also for `‖v‖ ≤ r/4`.
- `localExp_add`: `localExp μ q (v + w) = μ q (localExp μ q v) (localExp μ q w)` for
  `‖v‖, ‖w‖ ≤ r/8`. The proof uses `iterate_dbl_mul`:
  `Q^k (μ q x y) = μ q (Q^k x) (Q^k y)` whenever the iterates `Q^j x` and `Q^j y`, `j < k`, lie
  in the ball of radius `r/4`; this needs commutativity and associativity. The proof then
  passes to the limit with the continuity of `μ q`.
- `norm_localExp_sub_localExp_sub_le`: `localExp μ q - id` is `1/16`-Lipschitz on the ball of
  radius `r/16`; hence `norm_sub_le_norm_localExp_sub` and `injOn_localExp` (injectivity on
  that ball).
- `surjOn_localExp`: the image under `localExp μ q` of the closed ball of radius `r/16`
  contains the closed ball of radius `15 r / 256`, by Mathlib's
  `ApproximatesLinearOn.surjOn_closedBall_of_nonlinearRightInverse`.
- `localLog μ r q` is `Function.invFunOn (localExp μ q)` on the closed ball of radius `r/16`.
  `localLog_localExp` shows that it is a left inverse on the input ball: for `‖v‖ ≤ r/16`,
  `localLog μ r q (localExp μ q v) = v`. `localLog_mem` shows that it is a right inverse on the
  smaller output ball: for `‖y‖ ≤ 15 r / 256`, `localLog μ r q y` lies in the input ball and
  `localExp μ q (localLog μ r q y) = y`.
- `hasFDerivAt_localExp_zero`: the derivative of `localExp μ q` at `0` is the identity.

Joint continuity in the parameter:

- `continuousOn_localExp`: `(q, v) ↦ localExp μ q v` is continuous on `U × B̄(0, r/4)`. The
  approximants are continuous there (`continuousOn_approx`) and converge uniformly
  (`tendstoUniformlyOn_approx`), because the geometric error bound does not depend on `q`.
- `continuousOn_localLog`: `(q, y) ↦ localLog μ r q y` is continuous on
  `U × B̄(0, 15 r / 256)`, from the uniform inverse Lipschitz bound
  `norm_sub_le_norm_localExp_sub` and the continuity of `localExp`.
- `localLog_zero`, `continuousAt_localLog_zero`, `differentiableAt_localLog_zero`:
  `localLog μ r q` vanishes at `0`, is continuous there, and is complex differentiable there,
  as a continuous local left inverse of `localExp μ q`, whose derivative at `0` is the
  identity (Mathlib's `HasFDerivAt.of_local_left_inverse`).

`UniformLaw.mono` restricts a uniform law to a smaller parameter set `U' ⊆ U` and a smaller
radius `0 < r' ≤ r` with the same constant `C`.

## Smooth families

In the section `Smooth`, `P` is a complex normed space. The structure
`IsLocalCommGroupLaw μ q₀` says that `(q, a, b) ↦ μ q a b` is `C²` (over `ℂ`) at
`(q₀, 0, 0)`, and that near `(q₀, 0, 0)` the laws have `0` as right identity and are
commutative and associative. The theorem `IsLocalCommGroupLaw.exists_uniformLaw` gives
`ε > 0`, `r` and `C` with `UniformLaw μ (ball q₀ ε) r C`.

Proof: the derivative of `(q, a, b) ↦ μ q a b` is `C¹`, hence Lipschitz with some constant `L`
near `(q₀, 0, 0)` (`ContDiffAt.exists_lipschitzOnWith`). The identity `μ q a 0 = a` and
commutativity show that the partial derivative in `(a, b)` at `(q, 0, 0)` is `(a, b) ↦ a + b`.
So the derivative of the defect in `(a, b)` has norm at most `L ‖(a, b)‖`. The mean value
inequality on the convex ball `B̄(0, s)` in `K × K` then gives the Lipschitz constant `L s`.
Finally one takes `r ≤ 1 / (8 (L + 1))` smaller than `ε`.
