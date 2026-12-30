# Regular functions and twisted traces

This algebraic construction serves the study of semisimple support in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, I.5.1–2, pp. 119–122. It relates equations in the coordinate
algebra to invariant functions on points.

Fix a field \(F\) and a presentation \(j\colon\operatorname{Spec} B
\simeq G\) of an affine group scheme over \(F\). For \(x\in G(F)\),
`evaluate` is the algebra homomorphism \(B\to F\) corresponding to
\(j^{-1}x\). For a matrix representation \(\rho\) and a constant matrix
\(A\), `coordinate` forms the sum of the universal matrix entries
\(\rho_{ab}\) with coefficients \(A_{ba}\). Evaluating it gives
\(\operatorname{tr}(\rho(x)A)\) by matrix multiplication.

Conversely, `finite_coefficients` gives a single representation for any
finite subset of \(B\). Each member has the same evaluations as one of
these traces, with the matrix allowed to vary. The coalgebra construction
in `AffineLinearEmbedding` puts the subset in the linear span of entries
of a matrix of coefficients. Its comultiplication and counit identities
give the representation `coeffRep`. A matrix unit with reversed indices
extracts an entry under the trace pairing. Induction on the span then
gives the required matrices.

Suppose now that \(F\) is algebraically closed of characteristic zero,
\(G\) is connected reductive and \(\alpha\) is an automorphism. If a
regular function takes the constant value \(c_i\) on the twisted orbit
of each \(x_i\), `exists_trace_of_regular` gives one twisted trace taking
all the prescribed values. It applies the finite construction to the
singleton consisting of the regular function, then applies
`exists_trace_on` to project its matrix to an intertwiner.
