# Dilation and the scalar cutoff

Fix an ordered chamber meeting the positive angle cone. For \(s>0\),
precomposing a representative of \(\phi(\ell(X))\) with \(X\mapsto sX\)
gives a compactly supported representative of \(\phi((s\ell)(X))\).
The chamber collision distribution is invariant under that dilation,
so `unitaryLieChamberCutoffTransform_smul` proves that its cutoff
transform is homogeneous of degree zero in the covector.

At a fixed positive covector, the transform in the scalar test is a
multiple of evaluation at zero. To prove this, take a scalar test
\(\phi\) with \(\phi(0)=0\). The smooth function
\(h(t)=\int_0^1\phi'(ut)\,du\) satisfies \(t h(t)=\phi(t)\) by the
fundamental theorem of calculus. It vanishes for sufficiently large
positive \(t\), so its primitive based at such a point is zero above
that point. Cutting off the primitive on the negative axis gives a
scalar test \(\psi\) with \(t\psi'(t)=\phi(t)\) for \(t\ge0\).
The line derivative of the transform of \(\psi\) at \(\ell\) in
direction \(\ell\) therefore equals the transform of \(\phi\).
Homogeneity makes this derivative zero.

Subtracting a multiple of a test with value one at zero proves
proportionality for arbitrary scalar tests. The declaration
`unitaryLieChamberCutoffCoefficient` uses a fixed bump of value one
at zero to represent the coefficient as a function of the covector.
