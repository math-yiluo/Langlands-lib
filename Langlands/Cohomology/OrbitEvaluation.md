# Group cohomology by evaluation on orbits

Let a group \(G\) act on \(S\), and let \(V\) be a vector space over \(k\).
`Langlands.Cohomology.OrbitLinearTransport` assigns a linear map
\(T(g,s)\) from the copy of \(V\) at \(s\) to the copy at \(gs\).
The identity and composition laws for transport give a representation on
sections \(S\to V\), with action
\((g f)(s)=T(g,g^{-1}s)f(g^{-1}s)\). The stabilizer \(G_s\) acts on the
fiber at \(s\) by \(T(g,s)\). `cohomologyEval` restricts cochains to
this stabilizer and evaluates the coefficients at \(s\).

For a finite family \(a_j\) of representatives meeting each orbit once,
`cohomologyEval_pi_bijective` proves that these maps identify
\(H^q(G,S\to V)\) with the product of the fiber cohomology groups
\(H^q(G_{a_j},V)\).

The proof uses the restriction and evaluation form of Shapiro's lemma in
`Langlands.Cohomology.ShapiroExplicit`. For a representative \(a\), it sends
a section \(f\) to the coinduced function
\(x\mapsto T(x,x^{-1}a)f(x^{-1}a)\). In the reverse direction, write
\(s=g a_j\) and transport the value of the \(j\)-th coinduced function at
\(g^{-1}\) to \(s\). The coinduced equivariance verifies that these
constructions are inverse. The group cohomology functor preserves finite
products by additivity, so Shapiro's isomorphism on each factor gives the
claimed bijection. Evaluation at the identity of the coinduced function
is evaluation of the original section at its orbit representative.
