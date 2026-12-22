# Realizing a Weyl cocycle by a torus transporter

Let \(R\) be a maximal \(F\)-torus of a quasi-split group \(G\) over a
characteristic-zero field. Write \(K\) for an algebraic closure,
\(\Gamma=\operatorname{Gal}(K/F)\), and \(T\) for the image of \(R(K)\)
in \(G(K)\). Suppose a locally constant family \(n_\sigma\in G(K)\)
normalizes \(T\) and satisfies
\[
 n_{\sigma\tau}^{-1}n_\sigma\sigma(n_\tau)\in T.
\]
`DiagramWeylRealizationStatement` asks for a single \(c\in G(K)\) with
\[
 n_\sigma^{-1}c\sigma(c)^{-1}\in T
 \quad\text{for every }\sigma\in\Gamma.
\]
Thus \(c^{-1}Tc\) is Galois stable and conjugation by \(c\) carries its
Galois action to \(\operatorname{Ad}(n_\sigma)\sigma\) on \(T\).

This is an auxiliary assertion for the converse in Waldspurger,
*À propos du lemme fondamental pondéré tordu*, §2.6, p. 125.
The diagram calls for an intermediate
rational torus \(T_0\) and a transporter \(m_0\) in the connected fixed
group. Realizing the prescribed Weyl action in that group gives the
torus and transporter at the level of geometric points. The assertion
here also applies to nonelliptic tori.

One route uses `QuasiSplitRegularLieOrbitRationalStatement`.
The twisted action on \(\operatorname{Lie}(R)_K\) is semilinear since
the error in the cocycle law lies in \(T\). To find a regular fixed
vector, take a regular \(X_0\) and a finite Galois extension \(E/F\)
over which \(X_0\) is defined and through which the family factors.
For \(t\in E\) consider
\[
 X(t)=\sum_{\sigma\in\operatorname{Gal}(E/F)}
       \sigma(t)\operatorname{Ad}(n_\sigma)\sigma(X_0).
\]
This vector is fixed for the twisted action. For each root, its
differential on \(X(t)\) is a nonzero \(F\)-linear function of \(t\)
by independence of the field embeddings. The identity coefficient is
nonzero because \(n_1\in T\). The finitely many kernels cannot cover
\(E\) over the infinite field \(F\). For a regular choice \(X=X(t)\),
the geometric orbit is Galois stable. A rational representative \(Y\)
with \(\operatorname{Ad}(c)Y=X\) would give the required congruence,
since both \(c\sigma(c)^{-1}\) and \(n_\sigma\) transport \(\sigma(X)\)
to \(X\), and the centralizer of \(\sigma(X)\) is \(T\).
