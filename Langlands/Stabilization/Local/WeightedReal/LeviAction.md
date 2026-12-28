# The full Levi action of the normalized constant term

`LeviActionStatement` gives the vector integral needed to identify the
Levi action in a compact kernel. This is a derived consequence of split
averaging and the product formula for Haar measures. It uses the
normalized twisted constant term of Waldspurger, *La formule des traces
locale tordue*, §5.4, p. 125, with the Iwasawa measure convention of
Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. I, I.3.1, p. 56.

Let \(G\) be of inner type with split component \(Z\), zero group
\(G^0\), and maximal compact subgroup \(K\). For a parabolic pair write
\(M\) for its Levi, \(N\) for its nilradical subgroup, \(M^0\) for the
zero Levi and \(A\) for the split slice. The isomorphism
\(e:(M\cap G^0)\times Z\to M\) is multiplication. Take the pushforward
of Haar measures \(dm_0\,dH\) on \(M^0\times A\) by
\((m,H)\mapsto m\exp H\), using `zeroLeviZeroGroupEquiv` to identify the
zero group of the zero Levi with \(M^0\). Denote this measure by \(dl\).
Take Haar measures \(da,dn\) on \(Z,N\) and the model's compact Haar
measure \(dk\). Suppose the measure on \(G^0\) is the multiplication
pushforward of \(c\,dl\,dn\,dk\), and its product with \(r\,da\) pushes
forward to the Haar measure \(dg\), for \(c,r>0\). Then
\(dm=e_*(dl\,da)\) is Haar on \(M\).

Fix a twisted Levi chart with the given inclusions of \(M,N,K\) and a
point \(y\) whose image \(\delta=j(y)\) acts on \(K\) by \(\theta\).
Take continuous characters \(\psi\) on \(G\), \(\chi\) on \(Z\), and a
complex split parameter \(\nu\) with
\(\chi(\exp H)^{-1}=e^{\nu(H)}\) on the central split part. Assume
\(f(g)=\varphi(g\delta)\) is a smooth compactly supported test, and
\(F(h)=r\int_Z f(ah)\chi(a)^{-1}\,da\) is given as a continuous
compactly supported function on \(G^0\). Write
\[
 g(m)=\int_{K\times A\times N}
 c\psi(k) F(k^{-1}m\exp(H)n\theta(k))e^{\nu(H)+\rho(H)}\,dk\,dH\,dn.
\]
For any Hilbert representation \(\tau\) of \(M^0\) and vector \(x\),
both vector integrals in
\[
 \int_{M^0}\frac{g(m)}{\sqrt{\delta_P(y)}}\,\tau(m)x\,dm_0
 =\int_M e^{\nu(H_M(z))}\varphi_{\widetilde P}(zy)\,\tau(z_0)x\,dm
\]
converge absolutely and are equal. Here \(z_0\) and \(H_M(z)\) are the
zero Levi and split coordinates of \(z\). The constant term uses
\(dg,dm,\psi\). The scalar correction retains the chart modulus at \(y\),
and the vector \(x\) can already include the operator of a twist.
