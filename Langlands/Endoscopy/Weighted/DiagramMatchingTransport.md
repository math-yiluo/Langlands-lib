# The common Galois action of the two matching transporters

The converse in Waldspurger, *À propos du lemme fondamental pondéré
tordu*, §2.6, p. 125, requires two rational maps of tori. This
auxiliary statement isolates the Galois identities for them prior to
descent. It uses a characteristic-zero nonarchimedean local field
\(F\) in `Type` and geometric points over its separable closure.

Write \(i:T\to G\), \(j:U\to H\) for the reference tori, \(q=\xi\)
for the geometric quotient and \(v:C\to G\) for the map from the
simply connected derived cover of the neutral fixed group. Take
transporters **to** the reference tori, so the equations read
\[
 \delta=g^{-1}i(a)\dot\theta g,\qquad
 \gamma=h^{-1}j(q(a))h .
\]
Thus \(h\) is the inverse of the witness on the endoscopic side of
`DiagramOrigin.GeometricPair`. Assume the two centralizers are
commutative on geometric points and the two points are rational in
the charts of `DiagramCentralCocycle`. The reference data must admit
a pinning preserved by the twist and a fixed regular cocharacter.

For any geometric group element \(b\), put
\(m_\sigma(b)=b\sigma(b)^{-1}\).
`DiagramMatchingTransportStatement` gives \(c\in C\) satisfying
`DiagramReference.CompatibleTransport`. In detail, for every \(\sigma\)
there is an automorphism \(w\) of the geometric points of \(T\) with
\[
\begin{aligned}
 i(wx)&=\operatorname{Int}(m_\sigma(g))i(x)
       =\operatorname{Int}(m_\sigma(v(c)))i(x),\\
 j(q(w\sigma(x)))&=\operatorname{Int}(m_\sigma(h))\sigma(j(q(x))).
\end{aligned}
\]
The first equality compares the actions defining the two source tori
of the diagram. The second is equivariance of the transported quotient.

Here is a route to these identities. Write \(z_\sigma\) for the
discrepancy of the two rational charts, before applying \(q\).
Twisted rationality gives
\[
 m_\sigma(g)^{-1}i(a)\dot\theta m_\sigma(g)
      =i(z_\sigma^{-1}\sigma(a))\dot\theta .
\]
The regular Weyl transporter calculation yields \(w_\sigma\) with
\(q(w_\sigma\sigma(a))=q(z_\sigma a)\), since all the Weyl actions
fix \(z_\sigma\) by centrality. Lift these actions to normalizers
\(n_\sigma\) in \(C\), choosing the lift as a function of
\(m_\sigma(g)\) to ensure local constancy. Their cocycle law holds
modulo the preimage of \(i(T)\), the designated maximal torus in
\(C\). The reductive integral model of \(C\) gives quasi-splitness
by the henselian finite residue field theorem. Weyl cocycle
realization in \(C\) would then give \(c\).

On the endoscopic side the centralizer of \(j(q(a))\) is \(j(U)\),
by commutativity and maximality. Chart rationality and centrality
therefore imply that \(m_\sigma(h)\) normalizes \(j(U)\). For inertia
and the chosen Frobenius lift, `DiagramReference.inertia` and
`DiagramWeylComparison` express the right side of the second identity
as \(j(q(w'_\sigma\sigma(x)))\) for another fixed Weyl action.
At \(x=a\), endoscopic rationality gives exactly \(j(q(z_\sigma a))\).
The actions respect quotient fibres, so \(w'_\sigma w_\sigma^{-1}\)
fixes the class of \(z_\sigma a\), hence also that of \(a\).
Triviality of its Weyl stabilizer forces equality. Equivariance for
all Galois elements then follows by density, using local constancy
of the actions on each point.
