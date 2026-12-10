# Compact right averages of the regular covering Eisenstein series

Let `π : E → G(𝔸)` be a finite central covering with rational lift `σ`, `P` a
parabolic subgroup with Iwasawa compact `K`, and `φ` a function on `E`. The
Eisenstein series of `Langlands.Covering.CentralCoverEisensteinSeries` is

\[
E(\varphi,\lambda)(x)=\sum_{q\in P(F)\backslash G(F)}
\varphi_\lambda(\sigma(q)\,x),\qquad
\varphi_\lambda=\texttt{parameterTwist hK π φ λ},
\]

where `φ_λ(y) = φ(y) · H(π y)^λ` multiplies `φ` by the power `λ` of the
Iwasawa height of `P` (`IsIwasawaCompact.heightPower`), and the sum runs over
chosen representatives `q.out` of the rational cosets.

For a compact subgroup `B` of `E` with a finite Borel measure `ν` and a
continuous weight `a`, the right compact average is
`(A_aφ)(x) = ∫_B a(k) φ(x k) dν(k)` (`coverRightCompactKernelAverage` of
`Langlands.Covering.CentralCoverCompactKernelAverage`). This module shows that
when `B` lies over `K`, `A_a` commutes with the twist and, in the region of
absolute convergence, with the Eisenstein series, and that there the Eisenstein
series of `φ` and of all its averages are holomorphic in the parameter.

## Interchange

- `coverRightCompactKernelAverage_parameterTwist`: if `π(k) ∈ K` for all
  `k ∈ B`, then `A_a(φ_λ) = (A_aφ)_λ`. The Iwasawa height is right
  `K`-invariant (`IsIwasawaCompact.height_mul_right`), so
  `H(π(y k))^λ = H(π y)^λ` inside the integral.
- `coverRightCompactKernelAverage_eisensteinSeries`: if moreover `φ` is
  continuous and the twisted terms `φ_λ(σ(q) x k)` are bounded, uniformly in
  `k ∈ B`, by a summable sequence `b_q`, then
  `A_a(E(φ, λ))(x) = E(A_aφ, λ)(x)`. Each term `k ↦ a(k) φ_λ(σ(q) x k)` is
  continuous, hence integrable on the compact group `B`, and its integral of
  the norm is at most `(∫|a| dν) b_q`. These integrals are summable, so the sum
  and the integral can be exchanged (`integral_tsum_of_summable_integral_norm`);
  the term for `q` integrates to `(A_aφ)_λ(σ(q) x)` by the first result.
- `differentiableOn_eisensteinSeries_of_locally_summable_bound`: in linear
  coordinates `e : ℂⁿ ≃ X` on the parameter space, if near every point of a set
  `W` the twisted terms at `x` have a summable majorant, uniform on a ball, then
  `s ↦ E(ψ, e s)(x)` is holomorphic on `W`. Each term is holomorphic in `s`
  (`IsIwasawaCompact.differentiable_heightPower`), and a locally uniformly
  dominated series of holomorphic functions is holomorphic
  (`differentiableOn_tsum_of_locally_summable_bound` of
  `Langlands.Covering.KazhdanPatterson.KPEisensteinFlatHolomorphy`).

## The regular region

From here on `G` is connected reductive, `r` is a parabolic root presentation
with split tori, `π` is a finite central covering with rational lift `σ` and
unipotent lift `jU`, and `φ` is left invariant under the covering parabolic
subgroup `parabolicCoverSubgroup σ iU l jU` and of moderate growth for a
matrix representation `ρ`. The absolute convergence theorem
`coverEisensteinAbsoluteConvergence` of
`Langlands.Covering.CentralCoverEisensteinAbsoluteConvergence` gives a
threshold `R` such that the twisted terms have a summable majorant, uniform on
every compact set of points and every compact set of parameters regular for
`R`.

- `exists_regular_differentiableOn_eisensteinSeries`: for this `R`, the
  Eisenstein series of `φ` at each point is holomorphic on the parameters
  regular for `R`, in every linear coordinate system. The regular set is open
  (`isOpen_setOf_isRegularParameter`), so a closed ball around each regular
  point consists of regular points, and the majorant for the compact sets `{x}`
  and that ball feeds the previous result.
- `exists_regular_compactAverage_eisensteinSeries`: for the same `R`, if `φ` is
  also continuous, then for every regular `λ`, every compact subgroup `B` over
  `K` with a finite measure and every weight `w`,
  `A_w(E(φ, λ)) = E(A_wφ, λ)`; and the Eisenstein series of every such average
  is holomorphic in the parameter on the regular region, in every linear
  coordinate system. The interchange uses the majorant for the compact set of
  points `x B` (the continuous image of `B`) and the single parameter `λ`, in
  coordinates from `exists_complexParameterEquiv`. Holomorphy of
  `E(A_wφ, ·)(x)` uses the majorant on `x B` times `∫|w| dν`, which bounds the
  twisted terms of the average by `coverRightCompactKernelAverage_parameterTwist`.
