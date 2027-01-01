# Conjugation for equisingular Lie algebra orbits

`EquisingularConjugationStatement` gives the equisingular integral case
of Waldspurger, *Une formule des traces locale pour les algèbres de Lie
p-adiques* (1995), III.3(f), p. 50, with the normalization of I.5, p. 45,
and III.1, p. 48. Write \(x=g^{-1}\) in that formula, so that the tests
satisfy \(f'(\operatorname{Ad}(g)Y)=f(Y)\).

Fix Arthur heights for \(M\) in \(G\) over a nonarchimedean local field
of characteristic zero and an invariant nondegenerate symmetric pairing on
its ambient Lie algebra. Give each proper face \(Q\) parabolic coordinates
with Levi \(L_Q\) and heights for \(M\) in \(L_Q\) satisfying `RefinesFace`.
There exist complex-linear transforms on Schwartz–Bruhat tests given by
\[
 (T_{Q,g} f)(Y)=\int_{K_Q\times\mathfrak u_Q}
 f\big(\operatorname{Ad}(k^{-1})(i_{Q,*}Y+N)\big)
 v'_Q(kg^{-1})\,dk\,dN .
\]
`IsEquisingularFaceTransform` specifies absolute convergence, the prime
weight `facePrime`, the displacement normalization `EquisingularMatches`
for the additive Haar measure, and the parabolic transform and uniform
period properties. For each open group of input periods the output period
can be chosen independently of \(g\) and the input test.

Assume the full rational stabilizer of \(X\) lies in the image of \(M\).
For each proper face `CompatibleEquisingularOrbit` requires
\(i_{Q,*}z_Q=X\), containment of the Lie centralizer in the image of
\(\mathfrak l_Q\), the Iwasawa measure identity and a Haar-preserving
isomorphism of full rational stabilizers induced by \(i_Q\). Use the
associated quotient measures. Assume absolute convergence against every
test for the ordinary Arthur weight of \(M\) in \(G\) at \(X\) and of
\(M\) in each \(L_Q\) at \(z_Q\).

For each proper face the ambient integrand `equisingularFaceTerm` is
absolutely integrable. It is the product of \(f(\operatorname{Ad}(y^{-1})X)\)
with `orbitalFaceWeight` at \(g,y\). Its integral multiplied by the
half-discriminant `orbitalFactor` at \(X\) equals
\(J_M^{L_Q}(z_Q,T_{Q,g}f)\). The full formula is
\[
 J_M^G(X,f')=J_M^G(X,f)+\sum_{Q\ \mathrm{proper}}J_M^{L_Q}(z_Q,T_{Q,g}f).
\]
The determinant defining the half-discriminant is taken modulo the
generalized zero eigenspace. The empty face gives the first term on the
right. The refinement to individual absolute convergence follows by
factoring the face weight in Iwasawa coordinates and applying parabolic
descent to absolute values. This argument allows nonclosed orbits. The
limit construction of III.2 lies outside the statement.
