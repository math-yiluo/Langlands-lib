# The trace as an integral of normalized inverse coefficients

Kottwitz's proof of Lemma 3.1 replaces the pseudo-coefficient by a normalized
discrete-series matrix coefficient and expresses its ordinary elliptic orbital
integral in terms of the character evaluated at the inverse element. The trace
identity here gives the iterated integral used to identify a conjugacy average
with that character. [Kottwitz, *On the λ-adic representations associated to some simple Shimura varieties*, p. 659](https://doi.org/10.1007/BF02100620)

Let \(\mu\) be the measure on \(G_1=\{|\nu|=1\}\) used for the integrated
action. Put \(w_x=P(x)v\) and \(A_z(x)=\langle v,P(x^{-1})z\rangle\).
Unitarity gives \(A_z(x)=\langle w_x,z\rangle\). Assume \(d>0\) and that
for every pair \(z,z'\) the function \(x\mapsto\langle A_z(x),A_{z'}(x)\rangle\)
is \(\mu\)-integrable with \(d\) times its integral equal to
\(\langle z,z'\rangle\).

For a trace-class operator \(T\), `exists_traceClass_expansion` writes \(T\)
as a sum of operators \(z\mapsto\langle b_i,z\rangle a_i\). Each term of
\(d\langle w_x,Tw_x\rangle\) is \(d\langle A_{b_i}(x),A_{a_i}(x)\rangle\)
and has integral \(\langle b_i,a_i\rangle\) by the pairing assumption.
Its absolute value is bounded by
\(d(\|A_{a_i}(x)\|^2+\|A_{b_i}(x)\|^2)/2\),
whose \(\mu\)-integral is \((\|a_i\|^2+\|b_i\|^2)/2\). These integrals
are summable, so integrating the diagonal series gives the trace of \(T\).

For an integrated action supplied by `RealRepresentation.HasTrace`, apply
the bounded functional \(\langle w_x,\cdot\rangle\) to its Bochner
integral at \(w_x\). Unitarity rewrites the resulting scalar integrand as
\(f(y)b(x^{-1}y^{-1}x)\), where \(b(g)=d\langle v,P(g^{-1})v\rangle\).
The inner integral in \(y\) exists for each \(x\), varies integrably in
\(x\), and its integral is the given trace. The statement uses this order
of integration.
