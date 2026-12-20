# The class of a twisted object

`TwistedKernelClassStatement` gives the argument of Ngô, *Le lemme
fondamental pour les algèbres de Lie*, Lemma 8.2.6 and the beginning of
the decomposition following it, printed p. 144. It isolates the features
of the point set and its action used in this step of Proposition 8.2.5.

Let \(F\) be a nonarchimedean local field. Identify its completed maximal
unramified extension with \(E=K((t))\) for an algebraically closed field
\(K\), respecting integrality. Identify the integral disc with the power
series disc compatibly with the generic point. Assume \(\tau\) on \(E\)
corresponds to a lift of geometric Frobenius. For a torus \(T\) with smooth
geometrically connected integral model \(M\), let \(P\) be the group of
geometric framed twists, \(q:T(E)\to P\) the loop map, and \(s\) the
automorphism of \(P\) induced by \(\tau\). Fix a completed point map and an
isomorphism \(a:H^1(F,T)\to (P_s)_{\mathrm{tors}}\) satisfying
`IsFrobeniusComparison` for the transported loop map.

Take a morphism \(f:T\to G\) to an affine group of finite type with smooth
geometrically connected integral model \(N\). Put \(U=N(\mathcal O_E)\).
Suppose a \(P\)-set \(X\) with an \(s\)-equivariant permutation \(\delta\)
has periodic points only and torsion stabilizers. We require a map
\(D:X\to G(E)/U\) satisfying
\[
 D(q(z)m)=f(z)D(m),\qquad D(\delta m)=[\tau(g)]\quad\text{if }D(m)=[g].
\]
These hypotheses allow a realization as a subset of the affine
Grassmannian. Injectivity of \(D\) is unnecessary.

`KernelClassesOnCosets` packages the following conclusions for the action
groupoid of pairs \(x=(m,p)\) with \(p\delta(m)=m\).

* For every lift \(z\) of \(p\) and every representative \(g\) of \(D(m)\),
  the element \(g^{-1} f(z)\tau(g)\) belongs to \(U\).
* There is a class function \(\mathrm{cl}\) on objects, invariant along
  arrows, with values in the kernel of \(H^1(F,T)\to H^1(F,G)\) defined
  by `schemeH1Map`. Its image under \(a\) is the coinvariant class of \(p\).
* For any \(c\in H^1(F,T)\) and any \(p_0\) representing \(a(c)\), the
  fibre over \(c\) consists of the objects satisfying
  \(h p s(h)^{-1}=p_0\) for some \(h\in P\). This is the object property
  `Counting.twistClass` used to define a full subcategory.

A fibre can be empty. Realizing the point set of a particular affine
Springer fibre and establishing the action hypotheses are separate steps.
