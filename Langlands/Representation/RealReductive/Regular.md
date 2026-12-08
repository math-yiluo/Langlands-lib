# The Weyl discriminant and regular elements

The module `Langlands.Representation.RealReductive.Regular` uses
`R.adjoint g` on `R.lieAlgebra` for every `R : RealReductiveGroup 𝔸 G`.
`R.weylDiscriminantCoefficients g j` composes its real characteristic
polynomial with \(t \mapsto t+1\) and takes the coefficient \(D_j(g)\) of
\(t^j\) in \(\det((t+1)I-\operatorname{Ad}(g))\).

`R.weylDiscriminant g` is \(D_\ell(g)\), where `Nat.find` takes the least
index \(\ell\) for which \(D_\ell\) is nonzero somewhere on the identity
component \(G^0\). The shifted polynomial at \(1 \in G^0\) is monic, so its
leading coefficient supplies a witness. `R.IsRegular g` is the condition
that \(D_\ell(g)\ne 0\), and `R.regularSet` is the corresponding subset of `G`.

Wallach, *Real Reductive Groups I* (1988), §2.4.4, printed p. 63, uses
the coefficient at the rank of \(\mathfrak g_{\mathbb C}\) in this shifted
polynomial. The identity component gives that index. By Wallach §2.3.1,
printed p. 56, \(0\) has algebraic multiplicity at least that rank in
\(\operatorname{ad}(X)\). Exponentiating sends its zero eigenvalues to
\(1\) in \(\operatorname{Ad}(\exp X)\), so the coefficients below the rank
vanish near the identity and hence on \(G^0\) by real analyticity. For small
regular \(X\) in a real Cartan subalgebra, the nonzero root values
exponentiate to eigenvalues different from \(1\), so the coefficient at
the rank is nonzero there. In the connected case this gives the condition
in Knapp, *Representation Theory of Semisimple Groups* (1986), §V.4,
printed p. 130 before Theorem 5.22, that \(1\) has algebraic multiplicity
exactly the rank in the adjoint characteristic polynomial.

The index is chosen on \(G^0\) even though \(D_\ell\) is evaluated on all
of `G`. In the orthogonal group of
\(J=\left(\begin{smallmatrix}0&1\\1&0\end{smallmatrix}\right)\), the identity
component is the positive diagonal subgroup \(\operatorname{diag}(a,a^{-1})\),
which acts trivially on the one-dimensional Lie algebra. The shifted
polynomial there is \(t\), and the shifted polynomial at \(J\), which acts
by \(-1\), is \(t+2\). Taking the least index across the whole group would
select \(0\) and make the discriminant identically zero on \(G^0\).

## Elliptic regular elements

`R.IsEllipticRegular γ` combines `R.IsRegular γ` with compactness of
\(Z_G(\gamma) \cap {}^0G\), where `R.zeroGroup` supplies \({}^0G\).
In a connected linear semisimple group \({}^0G=G\), and the Cartan subgroup
containing a regular element is closed and of finite index in its
centralizer. Compactness of that centralizer is therefore equivalent to
the compact Cartan condition of Harish-Chandra, *Discrete series for
semisimple Lie groups II* (1966), printed p. 77, immediately before
Corollary 3 of Lemma 64.
