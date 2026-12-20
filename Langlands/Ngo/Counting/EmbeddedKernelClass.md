# Kernel classes from a stable embedding into cosets

`EmbeddedKernelClassStatement` is a criterion for applying the class
construction of Ngô, *Le lemme fondamental pour les algèbres de Lie*,
Lemma 8.2.6 and the decomposition on pp. 144–145. It isolates a sufficient
geometric condition on the set of points in Proposition 8.2.5.

Use an integral identification of the completed maximal unramified extension
of a nonarchimedean local field \(F\) with \(E=K((t))\) for \(K\)
algebraically closed, and a compatible identification of the discs. Write
\(\tau\) for the transported lift of geometric Frobenius. Let \(T\hookrightarrow G\)
be a closed immersion of a torus into an affine group of finite type over
\(F\), with smooth geometrically connected integral models \(M,N\)
respectively. Let \(P\) be the geometric framed twists for \(M\), with loop
map \(\kappa:T(E)\to P\) and Frobenius \(s\) induced by \(\tau\). Fix a
completed point map and an isomorphism \(a:H^1(F,T)\simeq (P_s)_{\rm tors}\)
satisfying `IsFrobeniusComparison` for the transported loop map.

Put \(U=N(\mathcal O_E)\). Suppose a \(P\)-set \(X\) embeds by \(D\) in
\(G(E)/U\), with \(D(\kappa(z)m)=f(z)D(m)\) for the given immersion \(f\).
Require only forward stability under Frobenius. Whenever \(D(m)=gU\),
the coset \(\tau(g)U\) belongs to the image.

There is a unique permutation \(\delta\) of \(X\) sending such an \(m\) to
the point over \(\tau(g)U\). It is equivariant over \(s\), each point is
periodic, and each element of its \(P\)-stabilizer has finite order.
`KernelClassesOnCosets` gives the integral relation
\(g^{-1}f(z)\tau(g)\in U\) for every pair of representatives of an object
\((m,p)\) with \(p\delta(m)=m\), and a class constant along arrows in the
kernel of \(H^1(F,T)\to H^1(F,G)\). Its image under \(a\) is the class of
\(p\), and its fibres are described by Frobenius conjugacy of the twists.
