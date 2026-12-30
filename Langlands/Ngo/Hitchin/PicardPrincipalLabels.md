# Principal changes of rational Picard frames

Let \(X\) be a smooth separated integral curve over an algebraically
closed field, with Noetherian underlying space. Work over the ground
field, with coordinates at all points and a parameter \(a\). Take an
affine flat locally finitely presented commutative group scheme \(J\)
over the parameter space. Use a smooth affine group scheme \(G\) on the
curve acting on \(V\), an invariant map \(\chi\) from \(V\) to the parameter
space, a Higgs object above \(a\) and a stabilizer evaluation for \(J\).
Write \(H\) for the pullback of \(J\) along \(a\) and \(\eta\) for the
generic point of the family curve over the ground field.

For a rational frame \(p\) of an \(H\)-torsor \(B\), write \(L_B(p)\)
for its family of local classes. Define `principalLabels` by
\(\pi(g)=L_H(g)\), viewing \(H\) as the trivial torsor. Then
`rationalLabels_smul` gives
\[
  L_B(gp)=\pi(g)L_B(p)\qquad(g\in H(\eta)).
\]
Indeed the left unit map from \(B\) to the contracted product of \(H\)
and \(B\) sends \(gp\) to the class of \((g,p)\), by equivariance
and the product's left action formula. Use `rationalLabels_eq_iff`
and `rationalLabels_product` to obtain the identity. Taking \(B=H\)
gives the homomorphism law.

For another torsor \(D\) with rational frame \(r\),
`iso_iff_principalLabels` says that \(B\) and \(D\) are isomorphic
precisely when \(\pi(g)L_B(p)=L_D(r)\) for some \(g\). Given an
isomorphism, translate the image of \(p\) to \(r\) by simple
transitivity. Conversely, equality of the labels of \(gp\) and \(r\)
gives the isomorphism by the comparison theorem.

`principalLabels_eq_one_iff` identifies the kernel with restrictions
of global sections. Compare the trivial torsor framed by the unit and
by \(g\). Equivariant automorphisms are translations, determined by
evaluation at the unit. In `principalLabelsFiber`, multiplication by
\(g\) after restriction identifies the set of global sections with
the fibre over \(\pi(g)\). A point \(j\) in that fibre has \(jg^{-1}\)
in the kernel. Its global extension is unique by `frame_ext_of_generic`,
since the family curve is integral and \(H\) is separated.
