# The Whittaker value at a small exponential

`Langlands.Endoscopy.Tempered.SmallWhittakerValueStatement` gives a
pointwise calculation for the comparison in AGIKMS,
[arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3), Appendix D.3–D.4,
pp. 185–189. It specializes the group normalization to the exponential
coordinates used to compare the transfer factors.

Let \(F\) be a nonarchimedean local field of characteristic zero with
separable closure \(K\). Use a quasi-split ordinary context with connected
reductive groups \(S,H\), its group factor data \(B\), and a group factor
\(\Delta\) satisfying `IsWhittakerNormalized` with scalar \(\varepsilon\)
and the residue-normalized absolute value on \(F\). Fix a diagram for
\(y\in\mathfrak h(F), x\in\mathfrak s(F)\) with representative \(z=x\)
and a `FactorChoice` \(c\) for it. Assume `B.Small` at the coordinate of
the target torus. This requires auxiliary data admitting specialization
at that coordinate, including the formula for the quasi-split part as
the product of the first and fourth factors.

Write \(d_S(x),d_H(y)\) for the positive square roots of the absolute
Lie discriminants. For any exponentials \(h=\exp y,\ g=\exp x\), the
group factor evaluated on the associated affine points is
\[
 w=\Delta(h,g)=\varepsilon\, I(c)\,\frac{d_S(x)}{d_H(y)} .
\]
Consequently any `OrdinaryData` \(E\) satisfying
\(w d_H(y)=E.\Delta(y,x)d_S(x)\) at this pair has
\(E.\Delta(y,x)=\varepsilon\,I(c)\).

This result uses the original splitting. It assumes the smallness and
normalization conditions at the indicated points and makes no assertion
about existence of a uniform neighborhood or of the exponential points.
