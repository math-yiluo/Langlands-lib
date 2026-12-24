# Continuation of rank-one transitions on compact types

`UnitaryContinuationStatement` gives a criterion for the analytic unitary
operators and transition identities in `ContinuedWeightStatement`. The
application is the normalization used in Arthur, *Canonical normalization
of weighted characters and a transfer conjecture* (1998), §2, in particular
the analyticity used on p. 8 in the proof of Proposition 2.3. This criterion
combines `AxisRemovableStatement` with continuity of unitary transitions.

Choose real linear coordinates \(e:a^*\to\mathbb R^n\) for a subspace
\(a\) of the ambient root space and put \(j(x)=ie(x)\). Let \(D\) be open
dense in \(\mathbb C^n\), with dense intersection with the imaginary space
in its relative topology. Put \(U=j^{-1}(D)\). For each chamber \(S\),
take an operator family \(F_S:H\to K_S\) depending weakly holomorphically
on the complex parameter in \(D\). Here \(H\) is a finite-dimensional
complex Hilbert space. All scalar linear observations of the operator are
assumed to have root hyperplane poles in the sense of
`HasRootHyperplanePoles`, with defining linear forms restricting to
nonzero real linear forms on \(\mathbb R^n\).

Suppose \(F_S(j(x))=M_S(x)\) for \(x\in U\), where the \(M_S(x)\) are
unitary identifications. Their values outside \(U\) are immaterial.
`TransitionsOn` requires that for two chambers \(S,T\) adjacent along
\(v\), the transition \(M_S(x)M_T(x)^{-1}\) be the same at any two
parameters in \(U\) with the same value on \(v\).

Then there are unitary identifications \(N_S(x)\) for all real parameters,
agreeing with \(M_S\) on \(U\) and given by the norm limits of \(F_S\)
through \(D\) at \(j(x)\). They are analytic on each vector and satisfy
`RankOneTransitions` on the entire parameter space. Thus even a fiber of
\(x\mapsto x(v)\) that misses \(U\) satisfies the transition identity.
