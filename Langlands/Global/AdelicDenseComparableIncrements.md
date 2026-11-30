# Comparable increments extend from a dense subset by continuity

Lemma 7.2 of Delorme (journal p. 26) fixes \(k_0,\delta>0\) and bounds the increment of the
difference
\(\Delta^T_{P_0}(E(\lambda),\Phi)^Z=\Omega^T_{P_0}(E(\lambda),\Phi)^Z-\omega^T_{P_0}(E(\lambda),\Phi)^Z\)
between the cutoffs \(T\) and \(T+S\) by \(Ce^{-\varepsilon\lVert T\rVert}(1+\lVert Z\rVert)^k\),
uniformly for \(\lambda\) in a bounded subset \(\Lambda\) of \(H^c\) (the set of
\(\lambda\in i\mathfrak a_P^*\) where the summands of \(\omega^T_{P_0}(E(\lambda),\Phi)^Z\) are
analytic for all \(Z\), Theorem 7.1 (i), journal p. 25) and \(Z\in\mathfrak a_G\), for \(T\),
\(S\) strictly \(P_0\)-dominant with \(d_{P_0}(T)\ge\delta\lVert T\rVert\),
\(\lVert S\rVert\le k_0\lVert T\rVert\) and \(\lVert T_0\rVert\le\lVert T\rVert\).
This module proves an elementary topological step about bounds of this form, under the
conditions of the derived Library statement described below (a root-regularity threshold for
the starting cutoff, both cutoff vectors in a common sector, and \(\lVert s\rVert\le\lVert t\rVert\))
rather than Delorme's conditions: if the discrepancies depend continuously on the parameter, a
bound on the bounded subsets of a dense part of the parameter set gives a bound of the same form
on all bounded subsets of the parameter set.

The step is derived; it is not in the source. It serves when the increment bound is first
obtained only on a dense subset of the parameter set, for instance where an auxiliary parameter
attached to the parameter lies in a dense open set on which some further data are available. The
module states and proves `DenseComparableIncrementsStatement` (proved by
`denseComparableIncrements`), and the auxiliary lemma
`isRegularTruncationParameter_add_of_mem_truncationSector`.

## Data and notation

`F` is a number field, `G` an affine group scheme over `Spec F`, locally of finite type, with
affine structure morphism, and `fam` a standard parabolic family of `G`, with maximal split torus
`fam.T` and real torus space `V fam.T`.

- `eT : V fam.T ≃ₗ[ℝ] (Fin nT → ℝ)` is a choice of real coordinates, used for the norm
  \(\lVert t\rVert\) (the sup norm) of a cutoff `eT.symm t`.
- `fam.truncationSector eT δ` (module `Langlands.Global.AdelicTruncationSectorGeometry`) is the
  set of coordinate vectors `t` such that `eT.symm t` lies in the real span of the coroots of
  `fam` and \(\alpha(\mathrm{eT}^{-1}t)\ge\delta\lVert t\rVert\) for every simple relative root
  \(\alpha\) of `fam`.
- `fam.IsRegularTruncationParameter R₀ T` (module
  `Langlands.Global.AdelicEisensteinTemperedTruncationEstimate`) says that `T` lies in the real
  coroot span of `fam` and \(\alpha(T)\ge R_0\) for every simple relative root \(\alpha\).
- `U` and `U'` are sets of parameters `x : Fin n → ℝ` (with the sup norm), and
  `Δ : (Fin nT → ℝ) → (Fin n → ℝ) → ℂ` is an arbitrary function: `Δ t x` is the discrepancy at
  the cutoff `eT.symm t` and the parameter `x`.

## The statement

`DenseComparableIncrementsStatement fam` says: for coordinates `eT`, a threshold `R₀`, sets
`U' ⊆ U` of parameters and discrepancies `Δ`, assume

1. `U ⊆ closure U'`, that is, `U'` is dense in `U`;
2. for every `t` with `eT.symm t` regular above `R₀`, the function `Δ t` is continuous on `U`
   (`ContinuousOn (Δ t) U`);
3. for every \(\delta>0\) and every bounded set \(B_0\subseteq U'\) there are \(B\ge0\) and
   \(\varepsilon>0\) such that
   \[
   \lvert\Delta(t,x)-\Delta(t+s,x)\rvert\le Be^{-\varepsilon\lVert t\rVert}
   \]
   for every \(x\in B_0\), all `t`, `s` in `fam.truncationSector eT δ` with `eT.symm t` regular
   above `R₀` and \(\lVert s\rVert\le\lVert t\rVert\).

Then the conclusion of hypothesis 3 holds for every \(\delta>0\) and every bounded set
\(B_0\subseteq U\), with the constants obtained for the bounded subset
\(U'\cap\{y:\operatorname{dist}(y,B_0)<1\}\) of `U'`.

The bound has the form of the comparable-increment hypothesis of
`TruncationAnalyticAssemblyStatement` (module `Langlands.Global.AdelicTruncationAnalyticAssembly`),
at the central point \(Z=0\) and with \(k_0=1\); the root-regularity threshold \(R_0\) for the
starting cutoff, the common sector `fam.truncationSector eT δ` of the two cutoff vectors and the
ratio \(\lVert s\rVert\le\lVert t\rVert\) are the conditions of that derived statement. There the
parameter set is `U = imaginarySlice ⁻¹' D`, where `imaginarySlice x` is the complex point
\((i\,x_j)_j\) and `D` is an open set of complex points, and the discrepancy at `x` is the
truncated pairing at `x` minus `f T (imaginarySlice x)`. That statement assumes the truncated
pairing continuous in `x` and `f T` holomorphic on `D`; composing the restriction of `f T` to `D`
with the continuous map `imaginarySlice` and subtracting it from the continuous truncated pairing
gives hypothesis 2 for its discrepancy. Delorme's Lemma 7.2 itself concerns arbitrary bounded
subsets of \(H^c\) and proves the bound directly; this module adds no analytic fact about
Eisenstein series.

## Lemma

`isRegularTruncationParameter_add_of_mem_truncationSector`: if `eT.symm t` is regular above `R₀`
and `s` lies in `fam.truncationSector eT δ` with \(\delta>0\), then `eT.symm (t + s)` is regular
above `R₀`. Indeed `eT.symm (t + s) = eT.symm t + eT.symm s` lies in the coroot span, and for every
simple root \(\alpha(\mathrm{eT}^{-1}s)\ge\delta\lVert s\rVert\ge0\), so
\(\alpha(\mathrm{eT}^{-1}(t+s))\ge\alpha(\mathrm{eT}^{-1}t)\ge R_0\).

## Proof

Fix \(\delta>0\) and a bounded \(B_0\subseteq U\). The set
\(B_1=U'\cap\operatorname{thickening}_1(B_0)\) of points of `U'` at distance less than one from
`B₀` is a bounded subset of `U'`, since the thickening of a bounded set is bounded. Hypothesis 3
for \(B_1\) gives \(B\ge0\) and \(\varepsilon>0\); these are the constants of the conclusion.

Fix \(x\in B_0\) and `t`, `s` as in the conclusion. Let \(W=U'\cap\operatorname{ball}(x,1)\).
Then \(W\subseteq B_1\), and \(x\) lies in the closure of \(W\): the open ball meets
`closure U'` at \(x\), so \(x\in\operatorname{ball}(x,1)\cap\overline{U'}\subseteq
\overline{\operatorname{ball}(x,1)\cap U'}\) (`IsOpen.inter_closure`). By the lemma, `eT.symm (t + s)`
is regular above `R₀`, so hypothesis 2 makes both `Δ t` and `Δ (t + s)` continuous within `U`
at \(x\in U\), hence within \(W\subseteq U\). The function
\(y\mapsto\operatorname{dist}(\Delta(t,y),\Delta(t+s,y))\) is therefore continuous within \(W\) at
\(x\), and it is bounded by the constant \(Be^{-\varepsilon\lVert t\rVert}\) on \(W\) by
hypothesis 3 for \(B_1\). A non-strict inequality between functions continuous within \(W\)
passes to points of the closure of \(W\) (`ContinuousWithinAt.closure_le`), which gives the bound
at \(x\).

Source. P. Delorme, *On the spectral theorem of Langlands*, Advances in Mathematics 426 (2023),
109107: Theorem 7.1 (journal p. 25) and Lemma 7.2 (journal p. 26).
[Published article](https://doi.org/10.1016/j.aim.2023.109107)
