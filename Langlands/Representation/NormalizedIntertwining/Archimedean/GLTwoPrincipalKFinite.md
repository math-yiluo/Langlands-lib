# `K`-finite functions of a real principal series of `GL_2(ℝ)`

Let `d` be a complex character datum with exponent `t` and `m = |weight d|`, and put `k = m + 1`. Let `PS(d)` be the smooth principal series `principalSeries ℝ 2` of the ordered pair of characters `cLow d = sgn^k |·|^{t - m/2}` and `cHigh d = |·|^{t + m/2}` (`psChar d`, characters from the module `RealTemperedFormProof`). With `β(g) = g₂₂ - i g₂₁` and the weight vectors of the module `GLTwoWeightVectors`, put, for `j ∈ ℤ`,

`P_j(g) = |det g|^{t - 3k/2 + 1} (det g)^k β(g)^{m - 1 - j} \overline{β(g)}^j`

(`psVector d j`). This module shows that each `P_j` is a `K`-finite function of `PS(d)`, for `K = O(2)`, and that the `P_j` span all `K`-finite functions of `PS(d)`. This is the usual description of the `K`-types of a principal series of `GL_2(ℝ)`. Every weight `≡ k (mod 2)` occurs once among the restrictions of the `P_j` to `SO(2)`.

## Statements

The group `O(2)`, with `r(θ) = blockRotation 2 0 θ` and `ε = diag(-1, 1)` (`epsUnit`):

- `unitaryCompact_two_cases`: every `k ∈ O(2)` is `r(θ)` or `r(θ) ε` for some `θ`.
- `epsUnit_eq`, `rot_pi_eq`: `ε = diag(-1, 1) · 1` and `r(π) = diag(-1, -1) · 1`, as products of a diagonal unit (`epsDiag`, `negDiag`) and the identity of the upper unipotent group.
- `eq_of_forall_rot`: two functions of the same principal series of `GL_2(ℝ)` that agree on all rotations are equal.
- `rot_add_pi`: a function `f` of a principal series satisfies `f(r(θ + π)) = χ(-1, -1) f(r(θ))`, where `χ` is the character `principalSeriesCharacter` of the torus.

The vectors `P_j`:

- `psVector_mem`: `P_j ∈ PS(d)`.
- `psVector_mul_rot`, `psVector_rot`: `P_j(g r(θ)) = e^{i(2j - m + 1)θ} P_j(g)` and `P_j(r(θ)) = e^{i(2j - m + 1)θ}`.
- `bottomEntry_mul_epsUnit`, `weightVector_mul_epsUnit`: `β(gε) = \overline{β(g)}`, so `w_{a,q,u,v}(gε) = (-1)^q w_{a,q,v,u}(g)`.
- `psVector_mul_epsUnit`: `P_j(gε) = (-1)^k P_{m - 1 - j}(g)`.
- `psVector_mem_kFiniteFunctions`: `P_j` lies in `kFiniteFunctions (PS(d)) O(2)`.

Spanning:

- `expMode_pi`, `expMode_add`, `half_one_add_neg_one_zpow`: `e^{izπ} = (-1)^z`, `e^{iz(θ + φ)} = e^{izθ} e^{izφ}`, and `(1 + (-1)^z)/2` is `1` for even `z` and `0` for odd `z`.
- `mem_span_psVector`: every `K`-finite function of `PS(d)` lies in the complex span of the `P_j`, `j ∈ ℤ`.

## Proofs

`unitaryCompact_two_cases` transfers `RealSmallOrthogonalHaar.orthogonal_two_cases` from the orthogonal group to `GL_2(ℝ)`. The reflection there is `signReflection 2 0`, whose matrix is `ε`. For `eq_of_forall_rot`, two principal series functions agreeing on `O(2)` are equal (`PrincipalSeries.eq_of_eqOn_unitaryCompact_of_mem_principalSeries`). On `r(θ) ε = ε r(-θ)` (`rot_mul_epsUnit`) both functions are the same multiple of their values at `r(-θ)`, because `ε` lies in the diagonal torus. `rot_add_pi` uses `r(θ + π) = r(π) r(θ)` and the transformation law at the torus element `r(π) = -1`.

`psVector_mem` is `weightVector_mem_principalSeries` with `u + v = m - 1`. The rotation formulas are `weightVector_mul_rot` with `v - u = 2j - m + 1`. Right translation by `ε` fixes `|det|`, changes the sign of `det` and conjugates `β`. Hence the right `O(2)`-translates of `P_j` are multiples of `P_j` or of `P_{m - 1 - j}`. They lie in a space of dimension at most two, which gives `psVector_mem_kFiniteFunctions`.

`mem_span_psVector`: let `f` be a `K`-finite function of `PS(d)`. By `exists_eq_sum_blockFourierCoefficient` (module `RealBlockFourierFinite`) there is `D` with

`f(r(θ)) = (2π)^{-1} ∑_{|n| ≤ D} a_n e^{inθ}`,

where `a_n` is the `n`-th left Fourier coefficient of `f` at `1`. Let `C = χ(-1, -1)`. Comparing `rot_add_pi` for `P_0` at `θ = 0` with `psVector_rot` gives `C = e^{i(1 - m)π}`. So `f(r(θ)) = (f(r(θ)) + C^{-1} f(r(θ + π)))/2`. Expanding both terms gives

`f(r(θ)) = ∑_{|n| ≤ D} c_n e^{inθ}`, with `c_n = (2π)^{-1} a_n` if `n + m - 1` is even and `c_n = 0` otherwise,

since `C^{-1} e^{inπ} = (-1)^{n + m - 1}`. For even `n + m - 1` and `j = (n + m - 1)/2`, `P_j(r(θ)) = e^{inθ}`. Hence `f` and `∑_{|n| ≤ D} c_n P_{(n + m - 1)/2}` are functions of `PS(d)` that agree on all rotations, and `eq_of_forall_rot` shows that they are equal.
