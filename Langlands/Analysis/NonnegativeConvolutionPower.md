# Moments of nonnegative convolution powers

Let \(\mu\) be an s-finite left invariant measure on a measurable group
with measurable multiplication and inversion, and let \(\nu\) be a
probability measure on a subgroup \(K\). Suppose a measurable weight
\(w\colon G\to[0,\infty]\) satisfies
\[
\int_K w(xky)\,d\nu(k)=w(x)w(y)\qquad(x,y\in G).
\]
Let \(f\colon G\to[0,\infty]\) be measurable, invariant under inversion
and left translation by \(K\). If \(f*f\le Cw\) for \(C\in[0,\infty]\),
then `nonnegativeConvolutionPowerMoments` gives, for every integer \(k\ge2\),
\[
\int_G \bigl(f^{*k}(x)\bigr)^2\,d\mu(x)
\le C \left(\int_G f(x)w(x)\,d\mu(x)\right)^{2k-2}.
\]
The omitted weight gives the mass formula
\(\int f^{*k}\,d\mu=(\int f\,d\mu)^k\) for every \(k\ge1\).

Left invariance of \(f\) lets us insert the \(K\)-average in the
weighted convolution integral. Tonelli and the product formula then
give multiplicativity of the weighted moment for powers. Inversion
preserves each power, so its square integral is \(f^{*2k}(1)\).
Associativity separates two of the factors, and the bound on \(f*f\)
leaves the weighted moment of \(f^{*(2k-2)}\).
