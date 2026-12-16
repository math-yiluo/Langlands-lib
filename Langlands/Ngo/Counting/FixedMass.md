# The orbital mass of one Frobenius conjugacy class

`Langlands.Ngo.Counting.FixedMassStatement` isolates the count for a single class in Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS **111** (2010), proof of Proposition 8.2.5, pp. 144–146. The measure convention comes from §1.7. The formulation for group actions separates this count from the geometric descent of the affine Springer fiber.

Let \(P\) act on \(M\), with compatible Frobenius maps \(\sigma,\tau\). In the twisted groupoid an object is a pair \((m,q)\) with \(q\tau(m)=m\). The property `twistClass` selects those pairs for which some \(h\in P\) satisfies \(h q\sigma(h)^{-1}=p\). Its full subcategory retains every arrow between the selected objects. By contrast, `FixedTwist p τ` is just the set of points satisfying \(p\tau(m)=m\).

For a left action of \(G\) on \(X\), let \(H\) be the closed stabilizer of \(x\) and let \(K\) be compact open of ambient Haar volume one. Use a compatible measure \(\nu\) on \(H\backslash G\) for Haar measures \(dg,dt\), with \(dt\) also right invariant. Assume the unit test of \(U\subseteq X\) admits a finite double coset transversal as in `IsUnitTransversal`. The descent inputs are

* a homomorphism \(\rho:H\to P\) with compact open kernel \(L\) and image \(\{h\mid hp\sigma(h)^{-1}=p\}\),
* a bijection from `FixedTwist p τ` to the cosets \(gK\) admitting a representative with \(g^{-1}x\in U\). Under this bijection an element \(a\in H\) carries one coset to another exactly when \(\rho(a)\) carries the corresponding points to one another.

The assertion is that the full subcategory has finitely many isomorphism classes and finite automorphism groups. For every \(\sigma\)-invariant character \(\chi:P\to\mathbb C^\times\), its weighted cardinality with weight \(\chi(q)\) equals

\[
\chi(p)\,\operatorname{vol}_{dt}(L)
\int_{H\backslash G}\mathbf 1_U(g^{-1}x)\,d\nu.
\]

In Ngô's calculation \(x=\gamma_\xi\), \(H=I_{\gamma_\xi}(F_v)\), \(K=G(\mathcal O_v)\), and \(L\) corresponds to \(J'_a(\mathcal O_v)\). The image condition encodes the available changes of trivialization at the chosen twist. The automorphisms at \(gK\) should consequently be counted by the index of \(L\) in \(H\cap gKg^{-1}\). The trivial character gives the unweighted contribution. Constructing the descent inputs in this setting and summing over the cohomology kernel are separate steps.
