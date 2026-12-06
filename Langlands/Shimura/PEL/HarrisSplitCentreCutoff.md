# Compactly supported tests on the full Harris real group

Write \(G\) for the real Harris similitude group and \(G_1\) for the section
\(|\nu|=1\) of its positive split-centre quotient. The product map
\((r,k)\mapsto r k\) identifies \(\mathbb R_{>0}\times G_1\) with \(G\). For Haar
measures \(\eta\) and \(\mu\) on the factors, `splitCentreMeasure` transports
\(\eta\otimes\mu\) to \(G\).

`HarrisSplitCentreCutoffStatement` gives a smooth compactly supported function
\(\varphi\) on \(G\) for each split-centre covariant test \(f\). It preserves
two-sided finiteness under any subgroup of \(G_1\) for which \(f\) is finite.
For every realization \(P\) of the inverse central character and every
Hilbert vector \(x\), Lean proves that \(\varphi(g)P(g)x\) is Bochner integrable
on \(G\) and that its integral is the value of `P.integratedTestFunction μ f`
at \(x\).

`harrisSplitCentreCutoff` uses a real smooth bump about \(1\) supported inside
the positive ray, divided by its strictly positive scalar Haar integral.
With the resulting cutoff \(\alpha\), it sets
\(\varphi(g)=\alpha(\sqrt{|\nu(g)|})f(g)\). In local real algebra coordinates
the scalar multiplier is recovered by applying a linear form with value
\(1\) at the identity to \(x\sigma(x)\). The absolute value and square root
are smooth on the resulting open set where the multiplier is nonzero.
The support is contained in the image of the product of the scalar cutoff
support and the support of \(f|_{G_1}\). The scalar coordinate is invariant
under translating on either side by \(G_1\), so multiplication by the cutoff
maps the two-sided translation span onto the new translation span.

On the product group the test covariance and the inverse central character
cancel, giving the integrand \(\alpha(r)f(k)P(k)x\). Its Bochner integral
factors, and the scalar integral is \(1\). This uses the section with both
signs of the multiplier and therefore applies whenever a negative component
exists.

This is the product-measure reduction from the split-centre tests of
Kottwitz, *On the \(\lambda\)-adic representations associated to some simple
Shimura varieties*, §3 (1992), to the compactly supported tests on real
points in Clozel–Delorme, *Le théorème de Paley-Wiener invariant pour les
groupes de Lie réductifs. II*, p. 194 and Théorème 1 (1990).
