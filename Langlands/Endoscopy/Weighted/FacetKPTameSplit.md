# Moy–Prasad Lie descent over a tame splitting extension

`Langlands.Endoscopy.Weighted.Facet.KPLieTameDescentSplitStatement` in
`Langlands.Endoscopy.Weighted.FacetKPTameSplit` states the following comparison.

Let \(l/F\) be a finite Galois extension of nonarchimedean local fields with
compatible valuations. Its ramification index \(e\) is prime to the residue
characteristic of \(F\), and the normalized orders satisfy
\(\operatorname{ord}_l(a)=e\operatorname{ord}_F(a)\) for \(a\in F^\times\).
Let \(G\) be an affine connected reductive group over \(F\). Assume that
\(G_l\) has a maximal algebraic torus split over \(l\).

Fix a valid `KPBuildingAssignment` satisfying unramified descent, a Galois
building action on \(B(G_l)\), and a tame descent embedding
\(\iota:B(G)\to B(G_l)\) for this action and index. On each side assume the
apartment axioms of the datum and adjoint compatibility of `kpLieFiltration`.
Write \(\mathfrak g(F)_{y,r}\) and \(\mathfrak g(l)_{z,s}\) for the resulting
`lieFiltrationOnBuilding` lattices. For every \(y\in B(G)\), \(r\in\mathbb R\)
and \(X\in\mathfrak g(F)\), the assertion is

\[
 X\in\mathfrak g(F)_{y,r}
 \quad\Longleftrightarrow\quad
 X_l\in\mathfrak g(l)_{\iota(y),e r},
\]

where \(X_l\) is `GenericLie.baseChangeMap 𝒪[F] 𝒪[l] l G X`. The comparison
includes zero and negative depths.

## Origin and scope

This is an internal restriction of `KPLieTameDescentStatement` from
`FacetKPTame`. The one additional hypothesis, `HasSplitMaximalTorus
(baseChanged F l G)` from `Langlands.GroupScheme.Torus.FiniteGaloisSplitMaximal`,
requires a commutative group scheme \(T\) over \(l\) and a morphism
\(i:T\to G_l\) satisfying both `IsSplitTorus T.toGrp` and `IsMaximalTorus i`.
Maximality is among algebraic tori. The split rank may increase under base change.

The choice of hypothesis comes from the split coordinates of a Waldspurger
chart. If `c` gives `ChevalleyLieCoordinates` for the upper group, the split
pinning `c.p` supplies the torus, inclusion and two proofs directly. The
comparison can thus be used at the field of those coordinates without assuming
any descent identity for arbitrary upper groups. This module states the
comparison and contains no proof of it.
