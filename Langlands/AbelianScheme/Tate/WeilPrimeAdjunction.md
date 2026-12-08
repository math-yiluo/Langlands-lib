# Adjunction for the rational prime-adic Weil pairing

Fix a prime \(p\), a quasi-separated base \(S\), an abelian scheme \(X/S\)
and a test scheme \(T\) over \(S\). The constructions use the polarized
finite-level prerequisites, a dual witness for \(X\) and finite Weil
transition compatibility. The Tate modules consist of sections over \(T\),
and the twist is formed over the global sections of \(T\).

For a rational homomorphism \(\lambda\) to the witnessed dual and rational
endomorphisms \(f,g\) satisfying \(f^\vee\circ\lambda=\lambda\circ g\),
`primeWeilAlongHom0_adjoint` proves
\(e_{\lambda,p}(V_p(f)x,y)=e_{\lambda,p}(x,V_p(g)y)\).

The proof lifts the two prime vectors to the full rational Tate module, applies rational Weil functoriality and the equation of rational homomorphisms, and projects the resulting equation to the prime twist. The prime projection commutes with the Tate action of rational homomorphisms.

For a supplied \(\mathbb Q_p\)-linear equivalence \(t\) from \(\mathbb Q_p\)
to the rational prime twist, `primeScalarWeilForm` is
\(t^{-1}(e_{\lambda,p}(x,y))\).
