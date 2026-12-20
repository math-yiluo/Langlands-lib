# The regular normalization of contracting tests

`germDilation` proves `GermDilationStatement`. Assuming the local character
expansion in a chart and square homogeneity of the orbital distributions,
it constructs contracting group tests for which the regular terms are
constant and each lower term carries a positive power of a radius tending
to zero.

This is the single-group calculation behind the comparison of regular terms
in Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations
and co-tempered A-packets of classical groups*, Appendix D.3, pp. 183–185,
and D.4, pp. 188–189 (`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).
The argument takes the measures and coefficients from the given germ
identity. Comparing two groups by transfer is a separate step.

## Chart and support

For an open partial homeomorphism \(e\), a test \(\varphi\) supported in the
source gives a test on the group by setting \(b(g)=\varphi(e^{-1}g)\) on
the target and zero elsewhere. The image under \(e\) of the support of
\(\varphi\) is compact and hence closed. The extension vanishes outside this
image. It is locally constant there and also on the target, by continuity of
the inverse and local constancy of \(\varphi\). These two open sets cover
the group. This proves `GermDilation.transport`.

For the regular dimension \(d\) let \(R_t\varphi\) denote `regularDilation`.
The support of \(R_t\varphi\) is contained in \(t^2\operatorname{supp}\varphi\).
Given any neighborhood of zero, the tube lemma for scalar multiplication at
\(\{0\}\times\operatorname{supp}\varphi\) shows that this last set lies
in the neighborhood for all sufficiently small \(t\). The lemma `GermDilation.small`
uses this with \(t_n^2\to0\).

Use `transport` to define \(C_n\varphi\) from \(R_{t_n}\varphi\) when its
support fits in the source, choosing the zero test otherwise. For each fixed \(\varphi\)
this gives the asserted chart compatibility eventually. For each neighborhood
of the identity apply `small` to its preimage under \(e\), which contains
a neighborhood of zero by continuity there and \(e(0)=1\). If
\(C_n\varphi(g)\ne0\), then \(g\) is in the target and
\(e^{-1}g\) belongs to the dilated support. Thus the group support
eventually lies in the chosen neighborhood.

## Modulus and Fourier factor

Write \(q(t)\) for `dilationRadius`. The equality between the field Haar
modulus and the residue-normalized absolute value follows from
`haarAbsoluteValueComparison` and `LinearHaarScaling.Internal.absE_units`.
`GermDilation.tendsToZero` uses `Plancherel.continuous_residueNormalizedAbsoluteValue`
to deduce \(q(t_n)\to0\). Positivity and multiplicativity of the Haar
modulus imply \(q(t)\ne0\) and \(q(t^{-1})=q(t)^{-1}\) for field units.

Write \(N=\dim_F Y\) and \(\varphi_s(y)=\varphi(s^{-1}y)\). The normalization
of `regularDilation` and the Fourier identity `pairingFourierSB_scalarDilation`
give, for \(T\) the chosen Fourier transform,
\[
  R_t\varphi=\frac{q(t)^d}{q(t)^{2N}}\varphi_{t^2},\qquad
  T(\varphi_{t^2})=q(t)^{2N}(T\varphi)_{t^{-2}}.
\]
Apply a distribution \(D\) satisfying `SquareHomogeneous F D m` with
\(m\le d\). The calculation `GermDilation.scaled` cancels the Haar factor and uses
homogeneity at \(t^{-1}\),
\[
 D(T(R_t\varphi)) = q(t)^d q(t^{-1})^m D(T\varphi)
                    = q(t)^{d-m}D(T\varphi).
\]
Finally, fix a representation \(\pi_a\) and a test \(\varphi\). The lemma
`small` puts the support of the dilated test inside the neighborhood for
this representation's germ identity for all sufficiently large \(n\).
Applying `scaled` term by term there gives
\[
 \Theta_{\pi_a,\mu}(C_n\varphi)
 =\sum_r c_{ar}D_r(T\varphi)
  +\sum_j q(t_n)^{d-d_j} b_{aj} E_j(T\varphi).
\]
The regular exponents are zero, and `CharacterGerm.smaller` makes every
lower exponent \(d-d_j\) positive. Together with convergence of the radii
this proves `Expands` for `CharacterGerm.onCharts`. The threshold for the
identity may depend on both \(a\) and \(\varphi\).
