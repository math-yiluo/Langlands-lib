# Weights acting as the identity on a finite-dimensional space of functions

`CompactWeightFiniteIdentityStatement μ x₀ 𝒲 act 𝒱` concerns a compact space
\(X\) with a Borel probability measure \(\mu\), a point \(x_0 \in X\) and a
complex subspace \(\mathcal W\) of \(C(X,\mathbb C)\). Assume that every
neighbourhood \(U\) of \(x_0\) carries a weight \(a\) in the uniform closure of
\(\mathcal W\) that vanishes outside \(U\) and satisfies
\(\int a\,d\mu = 1\) and \(\int |a|\,d\mu = 1\). Let
\(\mathrm{act} : Y \times X \to Y\) be any map with
\(\mathrm{act}(y, x_0) = y\). Let \(\mathcal V\) be a finite-dimensional space of
complex functions on \(Y\) that contains \(y \mapsto s(\mathrm{act}(y,x))\) for
every \(s \in \mathcal V\) and \(x \in X\), and such that each function
\(x \mapsto s(\mathrm{act}(y,x))\) is continuous. The conclusion is that one
weight \(b \in \mathcal W\) satisfies
\[
  \int_X b(x)\, s(\mathrm{act}(y,x))\, d\mu(x) = s(y)
  \qquad (s \in \mathcal V,\ y \in Y).
\]

The intended application is a compact group acting by right translation.
There \(\mathcal W\) consists of weights whose left translates span a
finite-dimensional space, and the result says that such a weight reproduces a
given finite-dimensional translation-stable space of functions. This is the
standard fact that a finite-dimensional continuous representation of a compact
group involves only finitely many isotypic components. Here it is obtained by
approximation alone, without Peter–Weyl theory.

## Proof

A finite-dimensional space of functions has a basis \(b_1,\dots,b_d\) and
finitely many points \(p_{i,l}\) such that every \(s \in \mathcal V\) equals
\(\sum_i \bigl(\sum_l a_{i,l}\, s(p_{i,l})\bigr) b_i\)
(`InductionStages.exists_decomposition`). Collect the values
\(b_i(\mathrm{act}(p_{i',l}, x))\) into a continuous map \(F\) from \(X\) to a
finite-dimensional coordinate space. The map \(c \mapsto \int c\, F\, d\mu\) is
linear on \(C(X,\mathbb C)\), and the image of \(\mathcal W\) is a
finite-dimensional, hence closed, subspace.

The vector \(F(x_0)\) lies in the closure of that image. Choose a normalized
weight \(a\) supported where \(\|F - F(x_0)\| < \varepsilon/2\), so
\(\|\int a F - F(x_0)\| \le \varepsilon/2\). Then replace \(a\) by a uniformly
close element \(b\) of \(\mathcal W\), which changes the average by at most
\(\|a-b\|_\infty \|F\|_\infty\). Hence some \(b \in \mathcal W\) satisfies
\(\int b F\, d\mu = F(x_0)\). This means the average of each \(b_i\) against
\(b\) has the value \(b_i(p_{i',l})\) at every point \(p_{i',l}\).

By linearity, the same holds for every \(s \in \mathcal V\) at the points
\(p_{i,l}\). The average \(y \mapsto \int b(x)\, s(\mathrm{act}(y,x))\, d\mu\)
lies in \(\mathcal V\) (`InductionStages.integral_mem`). The decomposition
determines an element of \(\mathcal V\) by its values at the points
\(p_{i,l}\), so the average equals \(s\).
