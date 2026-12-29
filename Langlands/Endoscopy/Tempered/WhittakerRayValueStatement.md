# Whittaker factors along a square ray

`Langlands.Endoscopy.Tempered.WhittakerRayValueStatement` extends the
small exponential calculation to a prescribed matching pair. The
motivation is the comparison of Whittaker and splitting normalizations
in AGIKMS, [arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3),
Appendix D.3–D.4, pp. 185–189. The extension uses the homogeneity of
the ordinary Lie factor under simultaneous rational square dilations.

Take a characteristic zero nonarchimedean local field \(F\), an
ultrametric normed algebraic closure \(K\) with continuous structure map,
and connected reductive \(S,H\) in an ordinary context with \(S\) on
both the source and quasi-split sides. For group factor data \(B\), let
\(\Delta\) satisfy `IsWhittakerNormalized` with scalar \(\varepsilon\)
for the given splitting and the residue-normalized absolute value.

Suppose the Lie data \(E\) have `KernelRows.Homogeneous`, so that
the rows are preserved and the factor is unchanged under
\((y,x)\mapsto(a^2 y,a^2 x)\) for \(a\in F^\times\).
Assume that on a neighborhood of zero in \(\mathfrak h(F)\), for
every \(y\) in the rows, every \(x\) in its image and all exponentials
\(h=\exp y,\ g=\exp x\), one has
\[
\Delta(h,g)\,d_H(y)=E.\Delta(y,x)\,d_S(x).
\]
Here the group arguments are converted to affine points, and \(d\)
denotes the square root of the absolute Lie discriminant.

Now fix any such row and image pair, with no neighborhood restriction.
Let \(d\) be a diagram for this pair with representative \(z=x\)
and suppose `B.AuxiliaryOn d`, meaning that the torus diagram admits
valid group choices with the auxiliary data for toral specialization.
Then every `FactorChoice` \(c\) on \(d\) satisfies
\[
E.\Delta(y,x)=\varepsilon\, I(c).
\]
No simultaneous choice of group data on all diagrams is required.
