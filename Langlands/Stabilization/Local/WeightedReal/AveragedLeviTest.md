# Smoothness of compact averages of Levi tests

`AveragedLeviTestStatement` is a smoothness lemma for the averaged Levi
term in the compact model of twisted induction. It is derived from the
ordinary construction `ParabolicPair.inducedLeviTest` for use in Levi
descent as in Mœglin and Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. I, V.1.2, p. 471.

Take a real reductive group \(G\), a parabolic pair \(P\), a complex split
exponent \(\nu\), and Haar measures \(da,dn\) on the split slice and
nilradical subgroup with their Borel structures. Let \(f\) belong to
`TestFunction R χ` for a split character \(\chi\), and \(F\) be a continuous
compactly supported function on the zero group agreeing there with \(f\).
Write \(t_F(k,k')\) for `P.inducedLeviTest` with these data and
\(q_F(k,k',m,p)\) for `P.inducedLeviTestCoefficient` before integration
in the split and nilradical coordinates \(p\).

There exists a compact subset of `P.zeroLeviSubgroup` containing the
topological support of every function
\[
  g(m)=\int_Y b(y)t_F(l(y),r(y))(m)\,d\tau(y),
\]
where \(Y\) is second countable compact Hausdorff, \(\tau\) is a finite
Borel measure and \(l,r:Y\to K\), \(b:Y\to\mathbb C\) are continuous.
Each \(g\) belongs to `TestFunction P.zeroLevi χM` for every split
character \(\chi_M\) of the zero Levi. Equivalently in this full-slice
model, it is smooth and compactly supported. Furthermore,
\[
 g(m)=\int_{Y\times(A_{\rm slice}\times N)}
       b(y)q_F(l(y),r(y),m,p)\,d(\tau\otimes(da\otimes dn))(y,p).
\]
The twisted diagonal uses \(Y=K\), \(l(k)=k^{-1}\),
\(r(k)=\theta(k^{-1})\) and \(b(k)=c\omega(k)\) with the Haar scalar
\(c\). Evaluation on the Levi zero group then uses
`P.zeroLeviZeroGroupEquiv`.
