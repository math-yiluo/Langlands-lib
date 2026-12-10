# Negative Cartan spectrum from polynomial annihilators

For an endomorphism \(T\) over a field and a vector \(v\),
`polynomialOrbitMap` sends \(q\) to \(q(T)v\). Its range is a
\(T\)-invariant subspace. If a monic polynomial \(p\)
kills \(v\), evaluation at \(v\) factors through reduction modulo \(p\).
The remainders have degree below \(\deg p\), so this invariant subspace
is finite dimensional.

Suppose the field is \(\mathbb C\), and each vector has a monic annihilator
whose roots \(z\) satisfy \(\operatorname{Re}(z+a)<0\) for a fixed scalar
\(a\). The shift \(T+a\) preserves the finite-dimensional invariant
subspaces just constructed. On an eigenvector of \(T+a\) of eigenvalue
\(\lambda\), the annihilator evaluates to zero at \(\lambda-a\).
Consequently \(T+a\) has locally finite negative spectrum.

With the three \(\mathfrak{sl}_2\) commutator identities, this spectrum
implies injectivity of every nonzero polynomial in the lowering operator
plus a Cartan-commuting perturbation. On a nonzero module the spectral
condition makes the Cartan action nonzero, so the existing lowering
operator theorem applies. On the zero module each endomorphism is
injective. This is the algebraic step in the argument of Wallach,
*Real Reductive Groups I*, §§8.3.8–9.
