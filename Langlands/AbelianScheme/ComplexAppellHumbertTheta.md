# Theta functions of sections of powers of a line bundle on a complex abelian scheme

This module attaches to every global section of a tensor power of a line bundle on a
complex abelian scheme an entire function on `ℂ^d`, its theta function, and proves its basic
properties. It also proves that complex points of an affine open are separated by regular
functions. The proof of `ComplexAppellHumbertAmplePositiveStatement` in
`ComplexAppellHumbertAmplePositiveProof` uses these results.

Throughout, `A` is an abelian scheme over `Spec ℂ`, `u : ComplexExponential A` is an
exponential `exp : ℂ^d → A(ℂ)` with period lattice `Λ = u.periodLattice`, `L` is a line bundle
on `A`, and `c : ExponentialCoordinate u L` are coordinates of `L` along `exp`, as in
`ComplexAppellHumbertStatement`.

## Evaluation of regular functions at complex points

`complexLocalValue A p U a` is the value at the complex point `p` of a regular function `a` on
`U`, and `0` when `p ∉ U`. The lemmas `complexLocalValue_of_mem`, `complexLocalValue_res`,
`complexLocalValue_mul`, `complexLocalValue_pow` and `complexLocalValue_one` unfold it and show
that it respects restriction, products, powers and `1`. By
`complexLocalValue_ne_zero_iff`, the value is nonzero exactly when the point lies in the
basic open `D(a)`: the value is the image of the germ of `a` under the stalk map of the
point, a local homomorphism to `ℂ`, so it is nonzero exactly when the germ is a unit.

`eq_of_forall_complexLocalValue_eq`: if `U` is an affine open and two complex points of `U`
give the same value to every regular function on `U`, the points are equal. Equal values give
the same membership in every basic open `D(g)`, `g ∈ Γ(U)`. These form a basis of the
topology of the affine scheme `U` (`IsAffineOpen.exists_basicOpen_le`), so the two underlying
scheme points are inseparable and hence equal. Mathlib's `ext_of_apply_closedPoint_eq` then
identifies the two `ℂ`-points, because `A` is locally of finite type over `ℂ`.

`isOpen_setOf_expPoint_mem`: `{z | exp z ∈ U}` is open for every Zariski open `U`. The value
of the regular function `1` along `exp` is `1` on this set and `0` off it, and it is analytic,
hence continuous, at every point of the set (field `analyticAt` of `ComplexExponential`).
`expPoint_add_period` and `exp_add_period` record that `exp(z + l) = exp z` for periods `l`.

## Charts and theta functions

For `s : L.powSections n`, a global section of `L^{⊗n}`, a `ThetaChart s` consists of an open
`V`, a frame `f` of `L` on `V` (`Scheme.Modules.IsFrameOn f V`), and a regular function `a` on
`V` with `s|_V = a • f^{⊗n}`, where `f^{⊗n}` is the Library's `powSection f n`.

- `ThetaChart.exists_mem`: every point lies in the open of some chart. Locally `L` has a frame
  (`OpenImmersionIdeal.exists_isFrameOn_of_isLocallyFreeRankOne`), its `n`-th power is a frame
  of `L^{⊗n}` (`isFrameOn_powSection`), and `s|_V` is a multiple of it.
- `ThetaChart.isUnit_res_coeff` and `ThetaChart.basicOpen_coeff_le`: on `V`, the coefficient
  `a` is invertible on `V ∩ X_s` and `D(a) ⊆ X_s`, where `X_s = L.sectionOpen s` is the open
  where `s` generates `L^{⊗n}`. Two frames on the same open differ by a unit
  (`exists_isUnit_smul_of_isFrameOn`), and a unit multiple of a frame is a frame
  (`isFrameOn_unit_smul`, `le_trivializationOpen_of_frame`).
- `coord_ne_zero_of_isFrameOn`: the coordinate `c(f)(z)` of a frame is nonzero wherever
  `exp z ∈ V`. By the nondegeneracy of `c`, some local section `e` has `c(e)(z) ≠ 0`; near
  `exp z` it is a multiple of `f`, and `c` is linear over regular functions.
- `ThetaChart.value ch z = a(exp z) · c(f)(z)^n`. By `localValue_eq_of_smul_eq` and
  `ThetaChart.value_eq`, two charts give the same value at every `z` with `exp z` in both
  opens: on the intersection, `f' = b • f`, so `a = a' b^n` and `c(f') = b(exp z) c(f)`.

`theta c s z` is the value of a chosen chart at `exp z` (`chartAt`), and by `theta_eq_value` it
is the value of every chart containing `exp z`. In terms of Mumford, *Abelian Varieties*, §3,
`θ_s` is the theta function corresponding to the section `s` of the analytic line bundle
`L^{⊗n}`, written in the trivialization `c^{⊗n}` of its pullback to `ℂ^d`.

- `analyticAt_theta`, `differentiable_theta`: `θ_s` is entire. Near `z` it agrees with
  `a(exp y) · c(f)(y)^n`, which is analytic by the analyticity of regular functions along
  `exp` and of the coordinates.
- `theta_add_period`: if `c.IsAppellHumbert F α`, then
  `θ_s(z + l) = e_l(z)^n θ_s(z)` for every period `l`, with
  `e_l(z) = appellHumbertFactor F.realForm α l z`. This follows from the transformation law of
  `c(f)` and `exp(z + l) = exp z`.
- `theta_ne_zero_iff`: `θ_s(z) ≠ 0` if and only if `exp z ∈ X_s`. The coordinate factor never
  vanishes, and `a(exp z) ≠ 0` means `exp z ∈ D(a)`, which lies in `X_s`; conversely `a` is a
  unit on `V ∩ X_s`.

## Sources

D. Mumford, *Abelian Varieties* (Tata Institute of Fundamental Research Studies in
Mathematics 5, Oxford University Press, 1970), literature ID
`mumford-abelian-varieties-full-scan`, §3, printed pp. 24–25 (PDF p. 17; PDF page `p` shows
the printed pages `2p − 10` and `2p − 9`): sections of `L(H, α)` as theta functions, the
holomorphic functions with `θ(z + u) = e_u(z) θ(z)`. The construction here is derived
from it: the theta function is defined from algebraic sections and the coordinates `c`, and
the transformation law comes from `ExponentialCoordinate.IsAppellHumbert`.
