# Summing the orbital masses over rational classes

`Langlands.Ngo.Counting.OrbitalMassStatement` is the summation in the proof of Ngô, *Le lemme fondamental pour les algèbres de Lie*, Proposition 8.2.5, pp. 144–146. It uses the rational classes and orbital integrals of §§1.5 and 1.7. The statement separates this step from the geometric construction of its inputs.

Consider a pointed geometric orbit with fixed point \(x\) for the action of \(\Gamma\). Write \(F=G^\Gamma\) for the rational group. The rational classes form a finite set. An `OrbitalFamily` supplies transporters \(g_c\), points \(y_c=g_c x\) and quotient measures \(\nu_c\). The maps \(\gamma\mapsto\gamma(g)\) are locally constant, so the transporter cocycle \(g_c^{-1}\gamma(g_c)\) defines the invariant used in the weighted sum.

Let \(P\) act on \(M\) with compatible Frobenius maps \(\sigma,\tau\). Choose \(p_c\in P\) so that the twist of each object in the twisted groupoid is Frobenius-conjugate to \(p_c\) for exactly one \(c\). This condition allows a class to contribute no objects. In the application the indexing uses the cohomology comparison of Lemma 8.2.4, the kernel condition of Lemma 8.2.6 and the rational orbit parametrization. For \(j\sigma(b)=b\) the transporter is \(b^{-1}\), whose cocycle at \(\sigma\) is \(b\sigma(b)^{-1}=j\).

Take a compact open subgroup \(K\) of volume one for \(dg\) on \(F\), a test set \(U\) and a common real volume \(V\). For each \(c\), `IsOrbitalModel` requires

* a closed stabilizer \(H_c\) of \(y_c\) in \(F\) and a finite unit transversal,
* a Borel quotient space and a right-invariant Haar measure \(dt_c\) on \(H_c\) compatible with \(dg,\nu_c\),
* a map of groups from \(H_c\) onto the twisted centralizer of \(p_c\) in \(P\), with compact open kernel of \(dt_c\)-volume \(V\),
* a bijection between `FixedTwist` at \(p_c\) and the cosets \(gK\) admitting a representative with \(g^{-1}y_c\in U\), intertwining the actions as in `FixedMassStatement`.

Under these hypotheses the twisted groupoid has finite skeleton and finite automorphism groups. Suppose a \(\sigma\)-invariant character \(\chi:P\to\mathbb C^\times\) and a weight \(w\) on locally constant cohomology satisfy \(w(\operatorname{inv}(g_c))=\chi(p_c)\) for every \(c\). The weighted cardinality with weight \(\chi(q)\) on objects of twist \(q\) equals

\[
 V\sum_c w(\operatorname{inv}(g_c))
    \int_{H_c\backslash F}\mathbf 1_U(g^{-1}y_c)\,d\nu_c.
\]

The sum is `kappaOrbitalIntegral` for the unit test. The specialization uses \(V=\operatorname{vol}(J'_a(\mathcal O_v))\). Verifying the hypotheses for affine Springer fibers and identifying the character with the local duality pairing are separate results.
