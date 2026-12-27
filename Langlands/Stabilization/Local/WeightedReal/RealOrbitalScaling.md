# The Levi discriminant in the real orbital pairing

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1
(2016), I.2.4, p. 34, fixes the normalization of orbital integrals.
II.1.2, pp. 185–186, and II.1.5, pp. 194–196, give the elementwise
weighted integral used over the real field in V.1.3, p. 474. The
discriminants on the two sides of the resulting pairing play different
roles.

Write \(t=(p,dm,dh)\) for a point of the real twisted Levi in the chart
with automorphism \(\tau\), a Haar measure on \(M(\mathbb R)\) and one
on the real points of its neutral algebraic centralizer \(M_p\).
The orbit measure in `OrbitalDatum` is compatible with \(dm,dh\).
`orbitalForm` gives the raw functional
\[
 O_t(f)=\int_{M_p(\mathbb R)\backslash M(\mathbb R)}
    \omega_M(x) f(x^{-1}p\tau(x))\,d\dot x ,
\]
with value zero when \(\omega_M\) is nontrivial on the denominator.
`orbitalGenerator` regards this form as a vector of `orbitalSpan O`.
`mwOrbitalGenerator` multiplies it by the positive real number
\[
 d(p)=D^{\tilde M}(p)^{1/2}
 =\left|\det(1-S\mid\mathfrak m/\ker(1-S))\right|^{1/2},
 \qquad S=\operatorname{Ad}(p)_{\rm ss}.
\]
Here `realDiscriminantRoot` takes the semisimple part of the twisted
adjoint differential. This is the operator version of the discriminant
at the semisimple part in I.2.4. The raw and normalized vectors use the
same neutral centralizer, including at singular points.

`RealOrbitalScalingStatement` asserts positivity and gives the unique
complex-linear automorphism \(e\) of the orbital span with
\(e(O_t)=I_t=d(p)O_t\). The assumptions for this change of coordinates
are absolute convergence of the orbital forms, continuity of the
character, local closedness of twisted orbits, transport of the neutral
subgroups by conjugation and their finite index in the full centralizers.
The factor is constant on each orbit, so the change respects conjugation
and measure changes. Independence on distinct orbits allows it to
descend to the span.

For a pairing \(\Phi\) on the raw generators, put
\(\Psi=\Phi\circ(e^{-1}\otimes 1)\), leaving the dual Haar line fixed.
The following prescriptions are equivalent for all \(t,dg,f\).
\[
\begin{aligned}
 \Phi(O_t\otimes dm^*)(f\otimes dg)&=J^{\tilde G}_{\tilde M}(p,\omega,f),\\
 \Psi(I_t\otimes dm^*)(f\otimes dg)&=J^{\tilde G}_{\tilde M}(p,\omega,f).
\end{aligned}
\]
Both right sides are `weightedJ X w t.point dg t.orbit.dh f`. In
particular the ambient discriminant in the elementwise formula is
unchanged. The first prescription is that of `RealOrbitalPairingStatement`.
Under its additional `ElementLaws` hypothesis, the second determines
exactly one pairing. This comparison concerns compact tests and the
orbital span. It does not establish convergence of the weighted limit
or an extension to all geometric distributions.
