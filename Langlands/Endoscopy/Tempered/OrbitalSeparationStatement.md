# Separation of Fourier transforms of orbital integrals

In Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations
and co-tempered A-packets of classical groups*, Appendix D.4, pp. 188–189,
the comparison of coefficients after regular nilpotent transfer uses separation
of the individual Fourier transforms. `OrbitalSeparationStatement` isolates
this step on **all** Lie algebra tests. The formulation also applies to the
separation in D.3, p. 185, whenever the same measure hypotheses hold.

Let \(Y\) be a finite-dimensional space over a nonarchimedean local field
\(F\), with its module topology and Borel sets. Fix a nontrivial continuous
unitary additive character \(\psi\) of \(F\), a nondegenerate symmetric
bilinear form \(\beta\) on \(Y\), and additive Haar measure \(\mu\) on \(Y\).
`pairingFourierSB` uses the convention
\[
  \widehat\varphi(y)=\int_Y \psi(\beta(y,z))\varphi(z)\,d\mu(z).
\]
The measure can have any Haar normalization.

Suppose a sigma-compact topological group \(G\) acts continuously on \(Y\).
Let \((x_i)_{i\in O}\) represent a finite family of distinct orbits. Equip
\(G_{x_i}\backslash G\) with a sigma algebra containing the opens and a
nonzero measure \(\nu_i\). Assume that the image of this measure under
\(G_{x_i}g\mapsto g^{-1} x_i\) is finite on compact subsets of \(Y\).
Let \(D_i\) be complex linear functionals on the Schwartz–Bruhat space
of \(Y\) given by `ActionOrbital.orbitalIntegral`,
\[
  D_i(\varphi)=\int_{G_{x_i}\backslash G}\varphi(g^{-1}x_i)\,d\nu_i(G_{x_i}g).
\]
Then the functionals \(\varphi\mapsto D_i(\widehat\varphi)\) are linearly
independent over \(\mathbb C\).

The assertion applies to invariant quotient measures and permits more general
measures with the stated properties. The application to nilpotent orbits
requires the finiteness of the orbital measures on compact sets. No assertion
about convergence of particular nilpotent orbital integrals, independence on
a restricted space of tests, or transfer of tests is included here.
