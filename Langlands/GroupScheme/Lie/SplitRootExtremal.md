# Extremality of split root vectors

`SplitRootExtremalStatement` treats a split pinning of an affine group of
finite type over a characteristic-zero field. If the simple root-coroot
matrix is symmetric, then each nonzero vector \(x\) in a root space is
extremal. This gives a linear functional \(c\) with
\([x,[x,y]]=c(y)x\) for every \(y\). The theorem
`isExtremal_of_typeE8_rootVector` uses symmetry of the \(E_8\) matrix.

Reflection induction extends symmetry from the base to all root-coroot
pairings. The symmetric pairings belong to \(\{-2,-1,0,1,2\}\), with
\(\langle\beta,\alpha^\vee\rangle=2\) only for \(\beta=\alpha\). The derivative
of \(\alpha^\vee\) grades the Lie algebra by these pairings. On a character
space, the adjoint of that derivative acts by the pairing with the coroot.
Grouping the split-torus weight decomposition by those pairings gives the
integer eigenspaces of the derivative.

If \(x\) lies in the \(\alpha\)-space, its bracket raises the grade by two.
The double bracket raises the grade by four. It therefore vanishes on each
weight space of grade greater than \(-2\), and sends grade \(-2\) into the
one-dimensional \(\alpha\)-space. A linear functional taking \(x\) to one,
composed with the double bracket, gives the claimed coefficient map.

This proves the root-element calculation before Lemma 6.34 of Platonov and
Rapinchuk, *Algebraic Groups and Number Theory* (1994), §6.8, printed
pp. 387–388. The proof uses the coroot grading directly on the actual Lie
algebra of the group scheme.
