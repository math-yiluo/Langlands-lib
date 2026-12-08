# Absolute convergence of the ordinary block-swap kernel

Let `F` be a number field with compact additive adele quotient. Let `T` and `T'`
be cuspidal realizations of ranks `r + 1` and `t + 1`, let `N = r + t + 2`, and
let `φ` satisfy `IsSection T T' φ`. The ordinary twisted kernel
`blockSwapTwistedKernel φ s g` evaluates the parameter twist at `w u(Y) g`,
where `Y` is a `(t + 1) × (r + 1)` adelic matrix, `w` is the block-swap Weyl
point, and `u(Y)` is the unipotent matrix with rectangle `Y`. Integrability is
for the rational covolume-one measure `rectangleMeasure F (t + 1) (r + 1)`.

## Results

Let `D = (t + 1)(r + 1)` and let `d` be the real dimension of the archimedean
matrix space of `D` entries. Then `blockSwapConvergenceThreshold F r t β₁ β₂`
is `max(d, D + 1) − (N/2 + β₁ − β₂)`.

`integrable_blockSwapTwistedKernel_of_slice_bound` takes a bound
`C |det m₁|_𝔸^β₁ |det m₂|_𝔸^β₂`, with `C ≥ 0`, for the absolute value of
the normalized Levi slice `δ_P(m)^(-1/2) φ(mk)` at every standard compact
point `k`. For `Re(s)` above the threshold, the kernel is integrable at
every standard compact point `g`.

`exists_integrable_blockSwapTwistedKernel` obtains the slice bound from
`IsSection T T' φ`. It gives a single real threshold that works for all
standard compact points and all parameters strictly to its right.

## Proof

Write `w u(Y) = p k` by Iwasawa decomposition. The evaluation point in the
slice bound is then `k g`, with Levi component `m` the Levi projection of
`p`. Left unipotent invariance and the Levi transformation of the twist give
the slice bound multiplied by `|levFactor s m|`.
`absDet_leviFst_mul_leviSnd` gives `|det m₁|_𝔸 |det m₂|_𝔸 = 1`, so
`norm_levFactor_mul_pairWeight` reduces the determinant powers to
`|det m₂|_𝔸^(-e)` with `e = Re(s) + N/2 + β₁ − β₂`.
The estimate `rpow_neg_absDet_le_majorant` bounds this power by a constant
times `majorant e Y`. The threshold guarantees `d < e` and `D + 1 < e`,
so `lintegral_majorant_lt_top` gives a finite lower integral of the majorant.
Continuity gives almost-everywhere strong measurability of the kernel.
Finally `exists_slice_bound` supplies `C`, `β₁` and `β₂` uniformly in `k`.

## Origin

The adelic intertwining integral is defined in Mœglin and Waldspurger,
*Spectral decomposition and Eisenstein series* (1995), §II.1.6, p. 87
(`moeglin-waldspurger-1995-spectral-decomposition`). The explicit bound here
uses the `GL_N` open-cell determinant calculation in
`CuspidalPairEisensteinOpenCellPointwise`, the normalized section slice bound
in `CuspidalPairEisensteinOpenCellSliceBound`, and the majorant integral in
`CuspidalPairEisensteinOpenCellMajorant`. Applying the slice estimate at
`kg` gives the bound for the ordinary kernel.
