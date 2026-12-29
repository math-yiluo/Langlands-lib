# The auxiliary stable class and its projection

`AuxiliaryClassesStatement` gives the class comparison in Waldspurger,
*L’endoscopie tordue n’est pas si tordue*, 15 May 2006 manuscript,
§5.1 (5), p. 55, in the rational charts of `SimultaneousTransfer`.
It isolates the assertion on points and rational conjugacy that precedes
comparison of the two stable orbital integrals.

Let \(J\to H\) be the auxiliary extension `E`, with compatible chart
automorphisms \(\varphi,\theta\), and let \(a\) be the point of an
ambient-regular row `p`. Write \(b=\pi(a)\). The two classes are the
rational points geometrically conjugate to \(a\) and to \(b\) for the
respective twisted actions. Projection restricts to a bijection of these
sets. For \(x,y\) in the first class and any \(z\in J(F)\),

\[
 z^{-1}x\varphi(z)=y
 \quad\Longleftrightarrow\quad
 \pi(z)^{-1}\pi(x)\theta(\pi(z))=\pi(y).
\]

The point \(b\) is regular, and the full fixed group in every
`E.Projection` of the row point is a torus. Any finite transversal
of the rational orbits upstairs gives one downstairs with an explicit
bijection of representatives induced by \(\pi\).

These conclusions use only characteristic zero and the algebraic data of
`NormData` and `Auxiliary`. The row hypothesis gives geometric strong
regularity even if the row has no rational source match.
`NormData.target_regular` and `NormData.target_torus` supply the
centralizer properties. The stabilizer comparison
`Auxiliary.fixes_of_project_fixes` permits Galois descent of the
conjugated point after lifting a geometric conjugator. This explains
why the comparison also works without local field or level hypotheses.
The assertion concerns neither the choice of quotient measures nor the
character of the auxiliary unit.
