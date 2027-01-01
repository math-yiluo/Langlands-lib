# Equisingular discriminants under Levi inclusion

`OrbitalRadicalStatement` gives the determinant calculation for parabolic
descent in Waldspurger, *Une formule des traces locale pour les algèbres
de Lie p-adiques* (1995), III.3 (1), (d), p. 49 and (f), p. 50, with the
discriminant of I.5, p. 45. It extends the regular calculation in
`Weighted.RadicalDeterminant` to the quotient discriminant of
`LieTrace.OrbitalDiscriminant`.

Work over a characteristic-zero nonarchimedean local field with a connected
reductive group \(G\) equipped with a symmetric nondegenerate invariant
pairing on its Lie algebra. Let a cocharacter define a Levi \(l:L\to G\)
by centralization and the Lie algebra \(U\) of the positive unipotent radical.
Write \(i=dl\). For \(z\in\mathfrak l\) suppose that
\(\ker(\operatorname{ad}(iz))\subset i\mathfrak l\). For any \(m\in L(F)\) set
\[
 d=\det(\operatorname{ad}(i(\operatorname{Ad}(m)z))|_U).
\]
Then \(d\ne0\) and
\[
 D_{\mathfrak g}(iz)=D_{\mathfrak l}(z)\,(-1)^{\dim U}d^2,
\]
where each \(D\) is the determinant modulo the generalized zero eigenspace
of the adjoint map. Thus the ratio of absolute half-discriminants is
controlled by the radical Jacobian even if \(z\) has a nilpotent part.

The zero weights give the Levi and the positive and negative weights pair
perfectly by invariance. Their adjoint restrictions are negative transposes
of each other. The centralizer hypothesis makes both restrictions injective,
so all generalized zero vectors come from the Levi. This explains why the
factor uses only one radical determinant squared.
