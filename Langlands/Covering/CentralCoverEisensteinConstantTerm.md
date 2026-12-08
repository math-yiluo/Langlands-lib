# Constant terms of covering Eisenstein series

`coverEisensteinConstantTerm` proves the covering form of the
constant-term formula of Bernstein–Lapid, *On the meromorphic
continuation of Eisenstein series*, §6.10, (6.17).
It takes a connected reductive \(G\) over a number field \(F\), the
source root presentation, and supplied Bruhat representatives and
geometric-lemma data. A finite central covering of \(G(\mathbb A_F)\)
has a rational splitting \(\sigma\) and compatible unipotent lifts
for the source and target radicals and for the inner radicals of
each Bruhat piece. The same compact \(K\) is Iwasawa for \(P\) and
for every inner source parabolic \(P_i\). The inducing function is
continuous, invariant under the lifted inducing subgroup, and of
moderate growth.

For sufficiently regular \(\lambda\), the constant term of the
Eisenstein series along \(V\) equals
\[
\sum_i \ \sum_{\gamma\in Q_i(F)\backslash Q(F)}
  I_i\bigl(C_{U_i}\phi,\ f_i^*\lambda;\ \sigma(\gamma)e\bigr).
\]
Here \(U_i\) is the inner source radical, \(V_i\) is the radical of
the inner target \(Q_i\), and \(f_i^*\lambda\) is the restricted
parameter. Each outer coset acts through the rational lift of
its chosen representative. With \(w_i\) the Bruhat representative,
\(I_i\) is the intertwining integral over
\((V_i\cap w_iU_iw_i^{-1})(F)\backslash V_i(\mathbb A_F)\).
The measure is induced by Haar measure on \(V_i(\mathbb A_F)\)
normalized by \(\operatorname{vol}(V_i(F)\backslash V_i(\mathbb A_F))=1\).
In the passage to the adelic-stabilizer integral of (6.17), the
rational quotient of the unipotent stabilizer has mass one.
The intertwining integrands are integrable and the series over
the outer rational cosets are summable.

The proof applies `coverConstantTermOrbitBound` to the twisted
inducing function. Its continuity and rational invariance allow
`coverConstantTermBruhat` to express the constant term as a sum of
stabilizer integrals. The geometric-lemma datum supplies the subgroup
structure for `coverGeometricUnfolding`. This identifies each stabilizer
integral with the integral of the inner constant term and proves its
integrability. The height power factors through the projection and is
constant under the inner source radical. It therefore factors out of
the inner constant term. The common Iwasawa compact identifies the
restriction of the source height power with the twist used in the
inner intertwining integrand.
