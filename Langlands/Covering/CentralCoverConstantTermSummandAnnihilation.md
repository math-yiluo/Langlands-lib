# Annihilating polynomials for covering constant-term summands

Over a number field \(F\), consider an affine, locally finite type group scheme \(G\), an outer group \(Q\) with geometric unipotent radical \(V\), and the Levi multiplication isomorphism \(M'\times V\to Q\). A Weyl term has source \(P_1\) and target \(Q_1\), with geometric unipotent radicals \(U_1\) and \(V_1\) and the specified rational Weyl conjugation of their Levi maps. The maps of \(P_1\) and \(V_1\) into \(G\) are closed immersions. The schemes \(P_1,V,V_1,M_1'\) are affine and \(M_1'\) is locally of finite type. The finite central topological covering has rational splitting \(\sigma\) and continuous homomorphic lifts of the adelic images of \(U_1,V_1\) agreeing with \(\sigma\) on rational points. Fix an Iwasawa compact for \(P_1\), and let \(\psi\) be continuous and invariant under the lift of \(U_1\).

Let \(b\) be a common lift of a Levi point of \(Q_1\) and a Levi point of \(Q\). It commutes with the rational lifts of the outer Levi, and the adelic image of \(V\) lies in that of \(V_1\). Write \(a=\sigma(w)^{-1}b\sigma(w)\) and \(T_s f(e)=f(se)\), and suppose \(D(T_a)\psi=0\) for \(D\ne 0\).

The outer sum uses chosen representatives of the right cosets of the intersection of the rational images of \(Q_1\) and \(Q\) in the rational image of \(Q\), acting through \(\sigma\). `CoverConstantTermSummandAnnihilationStatement` assumes integrability of the intertwining integrand and summability of this sum at each argument. For a twist \(\chi\) with \(\chi(b^k e)=h^k\chi(e)\) and \(h\ne 0\), it gives the following annihilating operator for the twisted summand.

\[
 \prod_{r\in\operatorname{roots}(D)}
   (T_b-\kappa x^\lambda h r).
\]

The root multiset retains multiplicities. Here \(\kappa\ne 0\) is the Haar ratio for the term and \(x^\lambda\) is the height multiplier of the corresponding point in its source Levi.

The proof `coverConstantTermSummandAnnihilation` first transfers \(D\) to the covering intertwining integral. Each rational coset representative is a Levi point times a radical point. The rational lift agrees with the unipotent lift on the latter, and conjugation by either the lifted Levi point or \(b\) preserves the lifted radical. Target radical invariance then lets the rational representative pass through the powers of \(b\) in the integral. The generic polynomial summation lemma carries the annihilator to the outer coset sum. The twist rescales its roots by \(h\), giving the covering analogue of the summand step of Bernstein–Lapid, §8.5.
