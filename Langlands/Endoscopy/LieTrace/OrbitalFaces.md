# Splitting a conjugated regular weighted integral

This is an intermediate identity for Waldspurger, *Une formule des traces
locale pour les algèbres de Lie p-adiques* (1995), III.3(f), p. 50.
Write \(H(y)=(H_P(y))_P\) for `chamberHeight A y`. The test convention
\(f'(\operatorname{Ad}(g)Z)=f(Z)\) corresponds to taking \(x=g^{-1}\)
in the conjugation formula. Right translation on \(G_X\backslash G\)
then puts \(v_M(yg^{-1})\) in the integral with the original test \(f\).

For each face \(Q\), `orbitalFaceWeight` is the product
\[
 v_M^Q(y)\,u_Q\big((H(yg^{-1})-H(y))_Q\big).
\]
Here \(v_M^Q\) is the weight for the Levi roots at the restricted heights
\(S\mapsto H_{Q\cup S}(y)\). The second factor is `splittingFunction`
at `faceHeight` of the difference. This is the exponential family
splitting in `Weighted.HeightSplitting`, applied to the sum of two
orthogonal sets. The empty set of positive roots represents the full
group, and its second factor is one.

`orbitalFaceJ` integrates this product against the orbit test and uses
the discriminant and quotient measure of `weightedJ`.
`OrbitalFacesStatement` asserts that each product descends continuously
to the quotient when the stabilizer lies in the Levi, that the orbital
integrands are absolutely integrable for regular \(X\) in characteristic
zero, and that
\[
 J_M^G(X,f')=J_M^G(X,f)+\sum_{Q\ne\varnothing}
    \operatorname{orbitalFaceJ}(X,Q,g,f).
\]
Every term here is an integral on the original orbit. Identification of
the proper terms with lower Levi integrals requires the parabolic change
of variables and the Jacobian in III.3(d). The statement does not treat
singular elements.
