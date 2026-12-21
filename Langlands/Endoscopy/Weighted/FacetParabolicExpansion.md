# A common expansion for a translated parabolic integral

`Facet.ParabolicExpansionStatement` states a paired version of Waldspurger,
*Endoscopie et changement de caractéristique, intégrales orbitales
pondérées*, Lemma 5.4, pp. 1791–1792, with the test spaces written as
finite sums as in §5.1. It concerns one parabolic and one representative
at a time. This module gives the statement only.

Use two realizations as in `FacetAveraging`, with the same invariant
Euclidean frame, special base position, residue field, root words and
descent data. The good characteristic bound is `WaldspurgerGood N` with
the character lattice rank at most \(N\). The parabolics have common root
labels \(q\), and their Levis \(L\) have common roots \(T\). The notation
\(R,S\) denotes the roots of \(G,M\).

`At.Moves` records the properties of the normalizer representatives used
to remove \(n_F\) in the first step of Waldspurger's proof. In each field
the representative lies in the special compact. Conjugation sends the
compact at \(v\) to the compact at \(v'\), and the inflation at \(v'\)
of \(\psi\) is the inflation at \(v\) of \(\varphi\) composed with
\(\operatorname{Ad}(n^{-1})\). Both positions satisfy the descent
equations. At each position the two fields have a common finite residual
action and a common finite grade at the specified depth. The tests
\(\varphi,\psi\) are also common. The formulation allows any representatives
with these properties and does not assert that such representatives exist.

For any function \(\chi:\mathfrak a_L\to\mathbb C\), the conclusion in
each realization reads

\[
 I_{Q,n}(\varphi,\chi;z)
   =c\,J_M^G(z,\operatorname{rea}(\varphi))
    +\sum_j c_j J_M^{L_j}(z,\operatorname{rea}(\varphi_j)).
\]

Here \(I_{Q,n}\) is `Realization.Parabolic.integral` of `FacetParabolic`,
including the reciprocal volume of \(U(F)\cap nK_v n^{-1}\).
Every \(L_j\) has roots containing \(S\), contained in \(T\), and
strictly contained in \(R\). If \(T\ne R\) then \(c=0\). For \(T=R\)
the ambient term uses the original test, as suggested by the averaging
formula of Lemma 5.5. Indeed the height on \(nK_v\) for the full group
vanishes and the height test is then constant.

The scalars and all lower Levi roots, transports, positions, depths and
grade tests are shared. `Parabolic.Expands` fixes their local realizations
before quantifying over regular toral \(z\) in \(\mathfrak m(F)\).
The formula uses any compatible normalized orbit measures for \(G,L\)
with the indicated stabilizer inclusions and any Haar measure on the
radical. The corresponding stabilizer inclusions and normalized measures
for the summands are existential. No equality of integrals between the
fields is assumed.
