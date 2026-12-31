# Exponential accuracy of finite combinations on a fixed Cartan

`CartanApproximationStatement` is an internal estimate for passing from
truncation to the geometric side in Waldspurger (1995), §V. It extends the
use of `CartanErrorStatement` to complex linear combinations of bounded
weights. In particular, the number of summands can depend on the scale.

Assume `OrbitalBoundStatement`. Take a connected reductive group over a
characteristic-zero nonarchimedean local field, with the affine and local
finite-type assumptions in Lean. Fix a regular element \(x\) and its
centralizer torus. Write \(\pi\) for projection to the left quotient by
this torus. There exists \(\varepsilon>0\) with the following property.

Take a kernel with coherent measures, two Schwartz–Bruhat tests \(f,g\)
and any additive Haar measure \(dZ\) on the Cartan of \(x\). For a weight
\(W\) on the square of the quotient let \(J(W)\) denote `fixedCartanPair`
with these tests and the kernel's quotient measure at \(x\). Let \(L\) be
a natural-valued function on the rational points and \(a>0\). For each
regular Cartan point \(z\), assume that every \(p\) at which either test
is nonzero on \(p^{-1}\cdot z\) admits a representative \(p'\) with
\(\pi p'=\pi p\) and \(L(p')\le a\,\mathrm{logScale}(z)\).

For \(D\ge0\) and an integer \(m\ge0\), there is \(B\ge0\) uniform in
\(R\ge1\) and in the following data. Let \(W_i\) be a finite family of
measurable complex weights and \(V\) another measurable complex weight.
Suppose \(\sum_i|C_i|\le D\) and, for all \(p,q\),
\[
|W_i(\pi p,\pi q)|\le D R^m,\qquad
|V(\pi p,\pi q)|\le D(1+L(p)+L(q))^m.
\]
Assume \(\sum_i C_i W_i(\pi p,\pi q)=V(\pi p,\pi q)\) whenever
\(L(p),L(q)\le aR\). Then each inner orbit integral at a regular Cartan
point and each Cartan integral for \(W_i,V\) converges absolutely, and
\[
\left|\sum_i C_i\int J(W_i)\,dZ-\int J(V)\,dZ\right|
\le B\exp(-\varepsilon R).
\]
The short-pair equality and the representative bound are geometric inputs.
