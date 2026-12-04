# Exponentials of the fibres of complex abelian families near a point

The module `Langlands.AbelianScheme.ComplexFamilyExponential` constructs, for an abelian
scheme `A` over a complex base `S`, a point `p` of `S` and adapted
chart data `D : ChartData A p` (module `Langlands.AbelianScheme.ComplexFamilyLocalLaw`), an
exponential map `K → A_q(ℂ)` of each fibre over the points `q` of a neighbourhood of `p`. It is
a group homomorphism, injective on a fixed ball, and jointly continuous in `(q, v)`; a local
logarithm on the total space inverts it near the zero section. The construction applies the
local exponential `localExp` of `Langlands.Analysis.LocalGroupLawExponential` to the local
group law `D.law` and extends it to all of `K` by multiplication in the fibre groups:
`exp_q(v) = N • exp_loc(q, v / N)` for `N` large. This is the relative exponential of the
smooth commutative analytic group `A → S` near `p`, written without manifold or Lie-algebra
language.

Small helpers: `exists_nat_bound` (for `c > 0` some `N > 0` has `x ≤ N c`),
`norm_natCast_inv_smul`, `norm_natCast_smul`, and `dist_pair_lt` (distance of a pair to
`(x₀, 0)` in a product with the max distance).

## Windows

A `Window` of `D` consists of radii `ε > 0` (in the base coordinates) and `r` (in the fibre
space `K`) and a constant `C` such that

- `uniform`: `D.law` satisfies `UniformLaw` on the ball of radius `ε` around `D.s₀` with
  fibre radius `r` and constant `C`, so that the quantitative results of
  `LocalGroupLawExponential` apply uniformly in the base point;
- `ball_sub`: that ball lies in the target of the base chart;
- `mem_target`, `fpt_eq`, `Pt_zero`, `pt_law`, `contDiffAt_chart`: on the ball times the closed
  `r`-ball of `K`, the adapted chart and the base and total space charts can be inverted, the
  fibre points with adapted coordinates are the points `D.Pt`, coordinate `0` is the zero
  section, `D.law` computes the sum in the fibre groups, and the adapted chart is `C²`.

`nonempty_window` constructs a window when `S` is separated over `ℂ` (the hypothesis of
`isLocalCommGroupLaw`): `IsLocalCommGroupLaw.exists_uniformLaw` applied to
`D.isLocalCommGroupLaw` gives the uniform law on some ball, and the remaining conditions hold
near the centre by the eventual statements of `ComplexFamilyLocalLaw`; `UniformLaw.mono`
shrinks the radii to a common `δ`.

`continuousOn_crd` and `Pt_crd` record that the adapted coordinates are continuous and
inverted by `D.Pt` on the domain of the charts.

## The base neighbourhood and the fibre groups

For a window `W`, `W.qball` is the set of points of `S` in the source of the base chart whose
coordinates lie in the `ε`-ball; it is open (`isOpen_qball`) and contains `p` (`mem_qball`).
`ofCoord_toCoord`, `toCoord_ofCoord` and `ofCoord_mem_qball` identify it with the coordinate
ball. For `q ∈ W.qball` and fibre coordinates in the closed `r`-ball: `crd_Pt` and
`continuousAt_Pt` (the adapted coordinates invert `D.Pt`, which is continuous),
`pt_law'` (`D.law` computes the sum of the fibre points `D.pt q a`), `fiberPoint_pt`,
`zeroSec_eq_Pt`, `pt_zero`, and `pt_injective` (`a ↦ D.pt q a` is injective).

## The exponential

The definitions `expN` and `exp` make sense for every point `q` of the base; all results below
assume `q ∈ W.qball`.

- `expN q N v = N • D.pt q (localExp D.law (toCoord q) (v / N))`.
- `pt_localExp_nsmul`: for `‖w‖ ≤ r/16` and `k ‖w‖ ≤ r/16`, `D.pt q (exp_loc(k w)) = k • D.pt q
  (exp_loc(w))`, by induction on `k` using `localExp_add` and `pt_law'`.
- `expN_mul`: `expN q N v = expN q (N M) v` whenever `N > 0`, `M > 0` and `‖v‖ ≤ N r/16`.
- `exp q v = expN q (⌈‖v‖/(r/16)⌉₊ + 1) v`; `exp_eq_expN`: it equals `expN q N v` for every
  `N > 0` with `‖v‖ ≤ N r/16` (both are equal to `expN` at the product of the two integers).
- `exp_small`: for `‖v‖ ≤ r/16`, `exp q v` is the fibre point of `localExp D.law (toCoord q) v`;
  `exp_zero`.
- `exp_add`: `exp q (v + w) = exp q v + exp q w`, using one common `N` for `v`, `w`, `v + w`,
  `localExp_add` and `pt_law'`. `expHom hq` is `exp q` as an additive homomorphism
  `K →+ A_q(ℂ)`.
- `exp_injOn`: `exp q` is injective on the closed ball of radius `r/16` (`injOn_localExp` and
  `pt_injective`); `exp_eq_zero_of_small`: a vector of norm at most `r/16` in the kernel is `0`.
- `continuousAt_exp`: `(q, v) ↦ complexAbelianFiberPoint A q (exp q v)` is continuous at every
  point of `W.qball × K`. Near `(q₁, v₁)` one `N` works, and the map is
  `D.Pt (toCoord q, localExp D.law (toCoord q) (v / N))` followed by the morphism
  `nsmulTot A N` (`fiberPoint_nsmul`); this is continuous by `continuousOn_localExp`,
  `continuousAt_Pt` and `continuous_rationalSchemePointMap`.

## The local logarithm on the total space

- `W.tball` is the set of points of the total space in the domain of the charts whose adapted
  coordinates lie in `ball D.s₀ ε × ball 0 (15 r/256)`; it is open (`isOpen_tball`).
- `W.lg z = localLog D.law r (crd z).1 (crd z).2`; `continuousOn_lg`: it is continuous on
  `W.tball` (`continuousOn_localLog`).
- `exp_lg`: for `z ∈ W.tball` over `q ∈ W.qball`, `‖lg z‖ ≤ r/16` and `exp q (lg z)` is the
  point of the fibre given by `z` (`toFiber A q z`).
- `zeroSec_mem_tball`, `lg_zeroSec`: the zero section over `W.qball` lies in `W.tball`, with
  logarithm `0`.
