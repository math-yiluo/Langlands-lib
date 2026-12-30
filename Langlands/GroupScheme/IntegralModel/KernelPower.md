# Powers in reduction kernels of two integral models

`IntegralModel.kernel_pow_map` compares two integral models \(M,N\) of
the same affine generic group over a nontrivially normed field \(K\).
The coefficient ring \(O\) is a local Bézout domain with fraction field
\(K\) and the induced topology. Its elements have norm at most one and
its maximal ideal consists of those with norm less than one. Let the
natural number \(p\) map into the maximal ideal. Suppose a continuous
endomorphism of the generic point group sends the generic point of an
integral section \(x\) of \(M\) to that of a section \(y\) of \(N\).
If \(x\) reduces to the identity, the reduction of \(y\) is killed by
some \(p^n\).

The argument generalizes the conjugation comparison in
`FacetOriginKernelPower`. It uses the square-zero method of
`IntegralModel.CongruencePowers` with a principal ideal chosen for \(x\).
For a finite set of algebra generators of the coordinate ring of \(M\),
the differences of values at \(x\) and at the identity belong to the
maximal ideal. Together with \(p\) they generate an ideal \(I=(d)\)
contained in that ideal. Agreement modulo \(I\) extends to all coordinates.

For \(j\geq 1\), the kernel of \(O/I^{j+1}\to O/I^j\) is square-zero
and killed by \(p\). Thus `Lie.affineKernel_pow_eq_one` kills the
corresponding group kernel by the \(p\)-th power. The coordinate
criterion `section_mod_iff` and induction give congruence of \(x^{p^n}\)
to the identity modulo \(d^{n+1}\).

Since \(\lVert d\rVert<1\), these sections tend to the identity in the
coordinate topology, hence also on generic points by continuity of
`integralPointMap`. Continuity and multiplicativity carry this convergence
to the generic points of \(y^{p^n}\). Each integral coordinate of \(N\)
is continuous on generic points. Eventually its values on this sequence
differ from the identity value by less than one in norm. Applying this
simultaneously to finitely many generators of the second coordinate ring
gives eventual trivial reduction, as required.
