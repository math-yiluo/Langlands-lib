# Endomorphisms on a subquotient

For submodules \(U,N\) of a module \(V\) over a commutative ring \(K\),
`submodulePairStabilizer` is the subalgebra of \(\operatorname{End}_K(V)\)
preserving \(U\) and \(N\). Restriction to \(U\) preserves the submodule
\(U\cap N\) of \(U\). Thus each endomorphism in the stabilizer induces an
endomorphism of \(U/(U\cap N)\).

`subquotientEndomorphism` is the algebra homomorphism taking this induced
action. On a class represented by \(v\in U\), evaluating a polynomial at
the induced endomorphism gives the class of the ambient polynomial action
on \(v\). The evaluation vanishes exactly when the ambient value belongs
to \(N\).
