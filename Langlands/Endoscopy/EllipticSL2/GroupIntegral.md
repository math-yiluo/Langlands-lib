# Torus mass in the elliptic orbital integral

In `Langlands.Endoscopy.EllipticSL2` let $F$ be a proper normed field,
$d$ a nonsquare, $T$ the norm-one torus, and $G=\mathrm{SL}_2(F)$. For
$z=a+b\sqrt d\in T$ regular ($b\ne0$) take either representative
$\delta_i$ for a unit $u$, and [compatible measures](Haar.md) $\mu,dt,\nu$.
For a continuous compactly supported function $f:G\to\mathbb C$,
`CompatibleOrbits.orbitValue_eq` gives
$$
 O_{\delta_i}(f)=\frac{1}{dt(T)}\int_G f(x^{-1}\delta_i x)\,d\mu(x).
$$
The integral on the right is `groupOrbit`. This relates the normalization
in [the two quotient integrals](Orbital.md) to an integral on a common
space. The motivating orbital difference is in T. Kaletha, *Lectures on
the Stable Trace Formula with Emphasis on SL₂*, pp. 58–59, (2.5.1)
(`singapore-endoscopy-beyond-2024`, PDF pp. 71–72, SHA-256
`4ecb5b7137ac4cb5ed7d544e3801c69232653837252c2787a475e8cf70096951`).

By [properness](ProperOrbit.md), the integrand on $G$ has compact support.
The Weil integral formula therefore applies. Averaging the integrand over
the centralizer leaves it constant in the integration variable, giving the
centralizer mass times the descended orbital function. Equality of the
ambient pushforwards identifies that mass with $dt(T)$, finite and strictly
positive by compactness and the Haar property on the centralizer. This
proves `CompatibleOrbits.groupOrbit_eq` and allows division.

Left invariance makes `groupOrbit` constant on conjugacy classes. Thus
`CompatibleOrbits.orbitValue_isConj` compares the integrals at conjugate
representatives even with different regular torus elements, units, indices
and quotient measure choices, provided $\mu$ and $dt$ are common.
