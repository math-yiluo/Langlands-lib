# The kernel criterion for a torus twist

`CompletedTorusKernelStatement` isolates the cohomological argument of
Ngô, *Le lemme fondamental pour les algèbres de Lie*, Lemma 8.2.6,
printed p. 144. It also gives the converse for the integrality test.

Let \(F\) be a nonarchimedean local field, \(K\) a separable closure,
\(I\) inertia and \(L\) the completion of \(K^I\). A lift of geometric
Frobenius induces a valuation-ring-preserving automorphism of \(L\).
Write \(\sigma\) for its action on points and on the Picard quotient.
For a torus \(T\) with smooth geometrically connected integral model
\(M\), put \(P=T(L)/M(\mathcal O_L)\). There is a completed point map
\(j:T(K)^I\to T(L)\) and an isomorphism
\[
e:H^1(F,T)\simeq (P_{\sigma})_{\mathrm{tors}}
\]
with `IsFrobeniusComparison`, given by evaluating an inertia-trivialized
cocycle at the lift and projecting its image under \(j\) to coinvariants.
Here \(H^1(F,T)\) uses locally constant cocycles.

For any morphism \(f:T\to G\) to an affine group of finite type over
\(F\), the induced map on separable points is Galois equivariant. Take
\(c\in H^1(F,T)\) and **any** \(z\in T(L)\) projecting to \(e(c)\).
Then \(f_*(c)\) is neutral in nonabelian cohomology exactly when
\(f(z)=g^{-1}\sigma(g)\) for some \(g\in G(L)\). For every smooth
geometrically connected integral model \(N\) of \(G\), neutrality is
equivalently the existence of \(g\in G(L)\) with
\[
 g^{-1} f(z)\sigma(g) \in N(\mathcal O_L).
\]
The latter condition is the fixed coset equation in Ngô's argument.
The converse produces a coset satisfying this equation. Membership of
that coset in an affine Springer fibre is a separate condition.
