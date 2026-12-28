# The averaged compact kernel and the normalized constant term

`LeviAverageStatement` compares the scalar test in `FullLeviKernel` with
the normalized twisted constant term of Waldspurger, *La formule des traces
locale tordue*, §5.4, p. 125. The Iwasawa measure convention is that of
Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. I, I.3.1, p. 56. The formula is a derived identity for scalar tests.

Let \(G\) be of inner type with zero group \(G^0\) and split component
\(Z=A_G\). Fix a parabolic pair with Levi \(M\), nilradical subgroup
\(N\), maximal compact \(K\) and Levi slice \(D=M\cap G^0\). Use the
multiplication isomorphism \(e:D\times Z\to M\). Give \(D,Z,N\) Haar
measures \(dl,da,dn\), take the compact Haar measure \(dk\) of the real
model, and set \(dm=e_*(dl\,da)\). Suppose the zero group measure is
\(c\) times the pushforward of \(dl\,dn\,dk\) by multiplication, and
\(dg\) is \(r\) times the pushforward of that measure times \(da\) by
multiplication, with \(c,r>0\).

Choose a twisted Levi chart whose Levi injection and identifications of
\(N,K\) are the given inclusions in \(G\). For a Levi point \(y\), write
\(\delta=j(y)\) and suppose \(\operatorname{ad}_\delta\) restricts to
the automorphism \(\theta\) of \(K\). Let \(\psi\) be a continuous
character of \(G\) and \(\nu\) a complex functional on the split part of
\(M\). Choose a continuous character \(\chi\) of \(Z\) with
\(\chi(\exp H)^{-1}=\exp(\nu(H))\) using the central split inclusion.
Given a function \(\varphi\) on the ambient twisted space, assume that
\(f(g)=\varphi(g\delta)\) is a smooth compactly supported global test
and that the compactly supported continuous function \(F\) satisfies
\[
 F(h)=r\int_Z f(ah)\chi(a)^{-1}\,da\qquad(h\in G^0).
\]

For \(m\) in `P.zeroLeviSubgroup`, integrate over the split slice
`P.splitPartSlice` with any Haar measure \(dH\). Write \(z=m\exp(H)a\)
and \(d=\delta_P(y)\) for the modulus on the chart radical. Then
\[
 \frac{1}{\sqrt d}\int_{K\times(\text{split slice}\times N)}
 c\psi(k) F(k^{-1}m\exp(H)n\theta(k))
 e^{\nu(H)+\rho(H)}\,dk\,dH\,dn
 =\int_{\text{split slice}\times Z}
 e^{\nu(\operatorname{splitCoord}(z))}
 \varphi_{\widetilde P}(z y)\,dH\,da .
\]
Here \(\varphi_{\widetilde P}\) uses \(dg,dm,\psi\). The two appearances of
\(dH\) use the same measure. `LeviModulusStatement` gives \(d=1\) when a
positive power of the twist acts on the radical by conjugation by an
element of the zero Levi. The statement makes no assumption of this kind.
