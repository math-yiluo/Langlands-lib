# Weighted orbital integrals along a square ray

`RegularRayStatement` gives a sufficient geometric criterion for the regular
limit used in AGIKMS, *Local intertwining relations and co-tempered A-packets
of classical groups*, Appendix D.3 and D.4. It specializes
`OrbitalLimitStatement` to quotient integrals on a Lie algebra with normalized
weights. The use of compact open patches at regular orbits is motivated by
Langlands and Shelstad, *On the definition of transfer factors*, §5.5.

Let \(Y\) be finite dimensional over a nonarchimedean local field \(F\) with
its module topology. A locally compact sigma-compact nonarchimedean group
\(G\) acts continuously, commuting with scalar multiplication. For a weighted
row \(A\) with representatives \(x_i\), stabilizer quotient measures
\(\nu_i\) and weights \(w_i\), `OrbitRow.ray` is

\[
 R_n(f)= (\rho^d)^n\sum_i w_i\int_{G_{x_i}\backslash G}
   f(s^{2n}g^{-1}x_i)\,d\nu_i(g),
\]

where \(s\in F^\times\), \(s^{2n}\to0\), and \(\rho\) is the Haar
modulus `dilationRadius s` of norm less than one. Use the regular dimension
\(d\) and orbital distributions of `CharacterGerm` with square homogeneity
in their respective dimensions. Suppose the fiber of a continuous invariant
map \(Y\to F^b\) through zero satisfies `FiniteCone` for these distributions.

For each regular term \(M_r\), `RegularSlices` asks for a compact open set
\(U\) with \(M_r(1_U)=m\ne0\) and all other regular integrals zero.
One index \(j\) has \(w_j=\Delta_r a\). Eventually all other dilated
orbits in the row miss \(U\), and

\[
 a(\rho^d)^n\nu_j\{g:s^{2n}g^{-1}x_j\in U\}=m.
\]

This is a local mass calculation with the original quotient measure.
Under these hypotheses \(R_n(f)\to\sum_r\Delta_r M_r(f)\) for every
Schwartz–Bruhat test. The criterion leaves the construction of the patches,
the weight and mass identities, and the finite orbit hypotheses explicit.
