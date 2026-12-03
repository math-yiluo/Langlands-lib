# Domination of the translated cutoff by finitely many fixed cutoffs

`RightTranslateGammaPrimeDominationStatement` fixes standard parabolics
\(R\subseteq P\), two truncation parameters, and a compact set of translating
elements. Whenever the two-height coefficient of the right-translate
expansion is nonzero, its value equals the \(\Gamma'\) coefficient at one
of a finite family of fixed displacements.

Write the point as \(p_0k\) in minimal-parabolic Iwasawa coordinates.
The height difference for the right translate is \(H_0(ks)\), since the
left parabolic logarithms cancel. Compactness of the product of the
Iwasawa compact and the translating set bounds each relative weight
coordinate of the displacement. Take the corners of the resulting box.
In the product formula for \(\Gamma'\), the factor at a root is nonzero
exactly when the root and weight tests differ. Choose the upper endpoint
of the weight coordinate when the root test is true and the lower endpoint
when it is false. At that corner each weight test retains its value, so
the whole coefficient is unchanged.

`integrable_mul_rightTranslateGammaPrime_of_fixed` uses the sum of the
norms of these finitely many fixed-displacement kernels as a majorant
for an almost everywhere strongly measurable translated kernel. This
transfers absolute integrability to the right-translate expansion from
absolute integrability at fixed displacements.

The estimate is derived from the product formula for Arthur's cutoff
and the compact-coordinate displacement in Jacquet–Lapid–Rogawski,
equations (26)–(27). [H. Jacquet, E. Lapid and J. Rogawski, *Periods of automorphic forms*, p. 194](https://www.math.columbia.edu/~hj/S0894-0347-99-00279-9.pdf#page=22)
