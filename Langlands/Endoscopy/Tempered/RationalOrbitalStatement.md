# Rational classes in a full twisted orbit

`RationalOrbitalStatement` gives the integral comparison for a single
full class after choosing the smaller rational classes inside it. This
is a derived measure calculation for the comparison between full and
connected matching in AGIKMS, *Local intertwining relations and
co-tempered A-packets of classical groups*, §1.6 pp. 22–23, §1.10
p. 30 and Remark D.2.2 p. 182. It deals with unnormalized orbital
integrals. Transfer weights and packet indices enter separately.

Let \(e:L\hookrightarrow G\) be a closed embedding of locally compact
Hausdorff groups intertwining continuous endomorphisms \(\sigma,\theta\).
Use Haar measure \(\nu\) on \(G\) and \(\mu=\nu.\mathrm{comap}(e)\)
on \(L\). Write \(x\cdot_\sigma p=x^{-1}p\sigma(x)\), and similarly
for \(\theta\). Fix \(\delta\in G\) and a finite list \(p_i\in L\).
Use `LeviOrbitMeasure` at each of these points for the compatible
centralizer and quotient measures.

`RationalOrbitData` records the following choices and hypotheses.

* The full orbit map from \(D\backslash G\) is a closed embedding,
  where \(D\) is the twisted centralizer of \(\delta\). Its centralizer
  measure is also left invariant.
* Choose \(a_i\in G\) with \(a_i\cdot_\theta\delta=e(p_i)\).
  For each \(y\in G\) there is exactly one \(i\) for which
  \(y\cdot_\theta\delta=e(x\cdot_\sigma p_i)\) for some \(x\in L\).
  In particular the entire full orbit belongs to the image of \(e\).
* The twisted centralizer \(C_i\) of \(p_i\) maps to \(D\) by
  \(c_i(z)=a_i e(z)a_i^{-1}\). Its measure is the comap along this
  homomorphism, and \(D=\coprod_j b_{ij}c_i(C_i)\) is a specified
  finite coset decomposition.

Then every Schwartz–Bruhat test \(f\) on \(G\) satisfies
\[
 O^\theta_\delta(f) = \sum_i O^\sigma_{p_i}(f\circ e).
\]
There is one term per rational class. The coset multiplicities in
`ComponentOrbitalStatement` are absorbed when disintegrating over
distinct classes with the above centralizer measures. The geometric
choices in `RationalOrbitData` are explicit inputs to the formula.
