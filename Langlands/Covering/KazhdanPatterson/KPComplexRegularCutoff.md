# Product cutoffs on the regular locus at complex places

Let $K$ be totally complex and let the matrix size be $r+1$. Write $D$ for the ordinary Weyl discriminant of a complex matrix group element and $s$ for `Real.smoothTransition`. In the complex model at each infinite place, form

$$
  c_m(y) = s(m\lVert D(y)\rVert - 1),\qquad
  \chi_m(x) = \prod_{v\mid\infty} c_m(x_v).
$$

`kpArchRegularCut m g` is the smooth compact kernel $\chi_m g$. The factor at a singular coordinate vanishes on a neighbourhood, so the closed support of the cut kernel consists of regular semisimple elements at every place (`kpArchRegularCut_regular`). Away from the zero set, smoothness follows from `contMDiff_kpComplexDiscriminant` and smoothness of the norm off zero. The product construction preserves `KPArchPureKernel` by multiplying each continuous compactly supported factor separately. This adapts the cutoff argument of `KPArchRegularApproximationProof` to arbitrary positive matrix size over complex completions.

For any Haar measure $\mu$ on the infinite group and locally integrable $\Theta$, `tendsto_kpArchRegularCut_pairing` gives

$$
  \lim_{m\to\infty}\int \chi_m(x)g(x)\Theta(x)\,d\mu(x)
   = \int g(x)\Theta(x)\,d\mu(x).
$$

The proof of `kpComplex_ae_discriminant_ne_zero` specializes the polynomial argument in `BaseChange.RegularSetOpenConull` to the trivial cyclic extension of the complex field. The polynomial zero set is null in matrix coordinates by `ae_eval_ne_zero`, hence also on the units by `measure_preimage_unitsVal_eq_zero`. For a continuous surjective group homomorphism $q$ onto the complex matrix group, almost all right translates $yq(x)$ in the variable $y$ have nonzero discriminant for each $x$. Fubini gives a single $y$ for which this holds for almost all $x$. Lifting $y$ and using left invariance removes the translate. This argument applies at all the finitely many infinite places. Thus $\chi_m$ is eventually one almost everywhere, and its norm is at most one. Dominated convergence gives the pairing limit. `tendsto_kpComplexRegularCutoff_integral` also gives convergence for any integrable function on a second countable locally compact group mapping continuously and surjectively onto the infinite group by a homomorphism.

These limits concern integrals. Passing to a sum of representation traces by this method requires an integral formula for that sum.
