# Compact tests on the central cover

For a cover by the $n$-th roots of unity of $\mathrm{GL}_r(F)$, let $o$ be
the order of the determinant of the projection. Write $W$ for the interval
$0\leq o(g)<rn$ in the cover, and $m$ for Haar measure on its full centre $Z$.
`kpCoverWindow σ m a u` is the product of the restriction of $u$ to $W$
(extended by zero) and the scalar $a$ divided by the central mass of $W$.
The definition uses `kpCentralWindowScale` for this reciprocal. This construction
combines the degree window for the cover with the normalized conjugate
coefficients of `KPFixedCentreNormalizedCoefficient`.

Assume $r>0$, $n$ is nonzero in $F$, the cover has the topology of an open
local splitting, and the smooth representation $\rho$ is quasicuspidal with
unitary central character $\chi$. For a normalized coefficient $u$ of $\rho$,
`IsKPNormalizedCoefficient.coverWindow` proves that the test is locally constant,
compactly supported and a supercusp form, with central average $a u$ against
$\chi$. Separately, `kpCoverWindow_anti` gives inverse transformation under
any element of the kernel acting by a unitary scalar.

* `eq_kpRadicalSection_range` identifies any subgroup projecting bijectively
  onto a standard unipotent radical. Inverting that projection gives a
  homomorphic section, which must coincide with `kpRadicalSection` by uniqueness
  of `blockUnipotentSplitting`.
* The lifted radical is closed and every compact subset lies in a compact
  subgroup. Its Haar measure is therefore right invariant. Its determinant
  degree is zero. For a proper parabolic its Jacquet coinvariants vanish by
  quasicuspidality. Applying `integral_kpWindowCoefficient_eq_zero` now kills
  the forward coefficient integrals with both left and right translations.
* The coefficient on the determinant kernel has compact support by
  `hasCompactSmoothDualCoefficients_kpDeterminantOrder_ker`. Cutting off the
  forward coefficient gives compact support and local constancy on the whole
  group. Conjugation and scaling preserve these properties and the vanishing
  integrals. Translation by the covering kernel preserves the cutoff, giving
  the inverse scalar law by conjugation.
* The normalized coefficient takes the positive formal degree at the identity.
  A central lift of a scalar uniformizer power has degree $rn$, so
  `centerAverage_scaled_degreeWindow` gives the claimed average.
