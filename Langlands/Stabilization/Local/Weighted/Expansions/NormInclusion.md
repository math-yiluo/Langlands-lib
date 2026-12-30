# Geometric conjugators and regularity for a translated kernel

`NormInclusionStatement` supplies the three geometric source properties in `NormFibre` for the extension by a torus in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, III.2.3–5, especially the correspondence comparison on p. 333.

Let \(G,H\) be connected reductive groups over a field of characteristic zero, let \(D\) be a torus and let \(i:G\to H\) be a closed embedding exhibiting \(G\) as the kernel of an fppf quotient \(q:H\to D\). Take a geometrically inner automorphism \(\theta\) of \(G\) and a rational point \(z\) of \(H\) satisfying \(i\theta=\operatorname{Int}(z)i\). These last data give the translated inclusion \(j(p)=i(p)z\) into the untwisted group \(H\).

Over the algebraic closure, \(j\) is injective. For each \(v\in H(\bar F)\) there exists **one** \(g\in G(\bar F)\) such that
\[
  v^{-1} j(p)v = j(g^{-1}p\theta(g))
  \qquad\text{for all }p\in G(\bar F).
\]
Finally, if \(p\) admits a `RegularModel` for the base change of \(\theta\), then \(j(p)\) admits one for the identity twist. These are geometric assertions. They do not require an analogous factorization of rational conjugators or a choice of corresponding pinned tori.
