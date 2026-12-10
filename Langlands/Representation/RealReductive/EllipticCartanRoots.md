# Roots of an elliptic Cartan subalgebra

The equivalence `ellipticCartanRootsEquivImaginaryRoots` identifies the roots of an elliptic Cartan subalgebra with its imaginary roots. It acts by the identity on the underlying root functionals.

For \(Y\) in the Cartan subalgebra, \(Y+Y^\dagger\) belongs to its split part and hence to the split centre by `inf_pSpace_eq_lieSplitComponent`. Its bracket vanishes on the complexified Lie algebra. Evaluating the bracket on a nonzero root vector for \(\alpha\) gives \(\alpha(Y)+\alpha(Y^\dagger)=0\). The trace pairing of that vector with its complex dagger gives \(\alpha(Y)=\overline{\alpha(Y^\dagger)}\) via `add_eq_zero_of_complexTraceForm_ne_zero`. Taking real parts proves that \(\alpha\) is imaginary.

For two positive systems \(P\) and \(P'\), every member of \(P'\setminus P\) is therefore imaginary. The lemma `imaginarySignature_eq_of_isEllipticCartan` evaluates the imaginary signature as \((-1)^{|P'\setminus P|}\). It takes a positive-system hypothesis on \(P'\) and allows any finite set \(P\) of functionals.
