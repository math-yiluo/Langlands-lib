# Sampling common regular rays in a real Levi

Let \(R\) be an induced real Levi space with orbital data \(C\), and
assume finite geometric outer order on the ambient components supporting
the Levi. Fix a rational equisingular index \(s\). Write \(S\) for
`locus (kEquiOrbit R s)`, the full fibre over its orbit.

`KOrbitalChambersStatement` assumes an `ArchOrbital.Chamber.Presentation`
of the invariant orbital quotient at \(S\). This includes a finite family
of finite-dimensional chambers, a common smooth parameter, and the
control of a complete stage by orbital derivatives specified in
`ChamberAtlas`. Assume `kLeviPatches` too. In each chamber some nonempty
open set of directions must have rays whose points for sufficiently
small \(t>0\) are common regular, in the component of \(s\), and
eventually in every neighborhood of the fibre there. The bound on \(t\)
may depend on the direction and the neighborhood.

There is a finite set \(P_n\) of such rays for each \(n\geq 0\),
independent of all tests and distributions, with the following properties.

* If for every \(n\) and \(q\in P_n\) the degree \(n\) coefficient
  of a quotient test along \(q\) is zero, its germ at \(S\) is zero.
* Each geometric distribution \(d\) over the orbit has finitely
  supported coefficients \(c_{n,q}\), with \(q\in P_n\). Let \(F\)
  satisfy `kEquiLocal` and let \(v\) be its common regular data as in
  `KOrbitalLeviPassage`. Each function \(v(q(t))\) agrees for all
  sufficiently small \(t>0\) with an extension \(g\) satisfying
  `ContDiffAt ℝ ∞ g 0`. The neighborhood of zero on which \(g\)
  is \(C^k\) can depend on the finite order \(k\). For every choice \(g_{n,q}\)
  of these extensions and every dual measure \(m\),
  \[
    F(\iota_s(d\otimes m))=m(\mathrm{vector}(C))
      \sum_{n,q} c_{n,q}\, g_{n,q}^{(n)}(0)/n!.
  \]
* Two such functionals agree on the entire measured summand if the
  differences of their data along the sampled rays are \(o(t^k)\)
  for every \(k\geq 0\) as \(t\to0^+\).

This is a finite sampling consequence of the local representation
conditions from Mœglin–Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 1 (2016), V.1.11, pp. 489–490, (1)–(4). It uses
the normalization of `kCommonData`, evaluation on the dual measure
coordinate. The detection assertion follows from the chamber hypotheses.
The presentation, open sets of directions, local representations and
regular comparison are separate inputs. The argument uses no global
comparison of trace formulas.
