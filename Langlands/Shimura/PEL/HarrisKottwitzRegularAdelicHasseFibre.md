# Rational classes in a regular Harris adelic fibre

Let \(D\) be central simple unitary data with signature charts \(C\), and
let \(G\) be its rational similitude group. For \(\gamma\in G(\mathbb Q)\),
`RegularAdelicRationalClasses D γ x y` consists of rational conjugacy
classes geometrically conjugate to \(\gamma\) whose images are ordinarily
conjugate to \(x\) in \(G(\mathbb R)\) and to \(y\) in
\(G(\mathbb A_f)\).

For regular \(\gamma\), `regularAdelicRationalClassesEquiv` takes \(x\)
and \(y\) to be the two diagonal images of \(\gamma\). It identifies
this fibre with the relative Hasse kernel of \(I_\gamma\to G\), where
\(I_\gamma\) is the scheme centralizer of \(\gamma\). Applying `Nat.card`
to this bijection gives `regularAdelicHasseMultiplicity`, the proof of
`RegularAdelicHasseMultiplicityStatement`.

The proof transports rational conjugacy along the rational coefficient
equivalence. The affine point equivalence over \(\overline{\mathbb Q}\)
identifies geometric conjugacy with conjugacy on the algebraic closure
cover. The adelic point equivalence sends a rational point to its real
and finite adelic diagonal images, so conjugacy in the adelic group is
equivalent to ordinary conjugacy in both factors. These correspondences
identify the two subtypes and descend to their rational conjugacy
quotients. `regularRationalCentralizerTorus` supplies a torus, and the
smoothness and geometric connectedness of this torus allow the use of
`adelicallyConjugateClassesEquivRelativeHasseKernel`.

This is the Harris similitude specialization of the Hasse-kernel
description of rational classes in an adelic conjugacy class. Kottwitz
uses the corresponding cardinal in *Stable trace formula: elliptic
singular terms*, Math. Ann. 275 (1986), §9.6, equation (9.6.2).
