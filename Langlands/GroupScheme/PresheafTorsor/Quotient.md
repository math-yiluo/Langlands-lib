# A quotient groupoid over a fixed base

Let \(G\) be a group scheme over \(S\) acting on the left on an
\(S\)-scheme \(Z\). `PresheafTorsor.QuotientObject G Z` describes the
groupoid of the quotient over \(S\). It uses fppf sheaf torsors, so the
definition requires no affine hypothesis on \(G\) and no choice of
representing scheme for a torsor.

An object consists of the following data.

* `P` is a `PresheafTorsor.Fppf G`. Its underlying presheaf `P.F` on
  schemes over \(S\) satisfies the sheaf condition for the fppf
  topology. The structure `P.action` gives a natural left action of
  \(G(T)\) on \(P(T)\). Any two sections over \(T\) differ by a
  unique left translate. For each \(T\), the sieve `sectionSieve`
  of maps \(U\to T\) for which \(P(U)\) is inhabited is covering.
  This expresses local existence of sections.
* `a` is a natural transformation from the torsor to `schemeYoneda`
  applied to \(Z\), satisfying \(a(gx)=g a(x)\) on every test scheme.

An arrow from \(A\) to \(B\) is an equivariant natural isomorphism
\(e:P_A\to P_B\) with \(a_B\circ e=a_A\). Inversion and composition
are those of natural isomorphisms. The groupoid instance verifies that
the inverse and composite again satisfy equivariance and compatibility.

This is the fibre description used for the quotient count in Ngô,
*Le lemme fondamental pour les algèbres de Lie*, §8.1, pp. 136–138
and §§8.1.9–12, pp. 138–140. The left action convention amounts to
writing a right torsor action as \(x\cdot g=g^{-1}x\). For a chosen
geometric section \(x\) and geometric Frobenius \(\sigma\), the element
\(p\) carrying \(\sigma x\) to \(x\) therefore satisfies
\(p\sigma(a(x))=a(x)\) by equivariance. The module defines the
groupoid at a fixed base. Descent to and from such Frobenius data is a
separate assertion.
