# Quadratic convolution and the local phase integral

`localPhase` proves [the local identity](LocalPhase.md) used to compare
the local constants of Waldspurger, *Le lemme fondamental implique le
transfert* (1997), §10.11, p. 229.

Write \(b\) for the bicharacter of \(q\). The Fourier transform preserves
the Schwartz–Bruhat space, so its product with \(q\) is integrable by
compact support. The inverse-phase product is itself Schwartz–Bruhat.

Apply [`Theta.integral_convolution`](../../Theta/WeilIndex/Defs.md)
to \(g(z)=f(-z)q(-z)^{-1}\). Changing \(z\) to \(-z\) in the convolution
and using \(q(x+z)=q(x)q(z)b(x,z)\) gives
\[
 \int g(z)q(x-z)\,d\mu(z)=\widehat f_{\mu,b}(x)q(x).
\]
The same change of variable makes the integral of \(g\) the required
inverse-phase integral. The convolution formula therefore gives the
asserted scalar for the original Haar measure.

Finally choose a compact open subgroup \(L\) on which \(q\) is one.
Multiplying its indicator by \(q^{-1}\) leaves the indicator unchanged.
Its integral is \(\mu(L)\), finite by compactness and positive because
\(L\) is nonempty and open.
