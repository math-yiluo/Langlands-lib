# The product Moy–Prasad square from the torus and root squares

## Setting

Let \(F\) and \(L\) be non-archimedean local fields with maximal unramified
extensions \(K_F\), \(K_L\) and valuation rings \(O_F\), \(O_L\)
(`inertiaFixedField`, `fixedFieldIntegers`). Let \(H\) over \(K_F\) and \(H'\)
over \(K_L\) be groups with building data \(B\) and \(C\)
(`MaximalUnramified.BuildingData`) whose centralizers \(Z_B\), \(Z_C\) are tori
\(T\), \(T'\) (`centralizerTorus`), with inclusions \(j\colon T\to H\) and
\(j'\colon T'\to H'\), and let \(x\), \(y\) be points of their apartments.
Write \(J_{x,r}\) for the depth group (`minimalCongruentMoyPrasad`),
\(\mathfrak g_{x,r}\) for the depth Lie lattice (`moyPrasadDepthLie`),
\(T_r\) and \(\mathfrak t_r\) for the depth subgroup and Lie lattice of \(T\)
(`minimalCongruentPoints`, `minimalCongruentLie`), \(U_{a,x,r}\) for the root
block of an indivisible root \(a\) (`rootBlockSubgroup`) and
\(\mathfrak u_{a,x,r}\) for its part of the depth Lie lattice
(`moyPrasadRootBlockLie`). The specified product comparison
(`IsMoyPrasadProductHom`, module `KPMoyPrasadProductHom`) restricts on the
torus image to the weakly induced torus comparison
(`moyPrasadWeaklyInducedTorusHom`) and on each indivisible root block to the
specified root-block comparison (`IsMoyPrasadRootHom`). `MoyPrasadHom.Commutes
f d φ ψ` says that \(g'=f(g)\), \(Y=d(X)\) and \(\varphi(g)=[X]\) imply
\(\psi(g')=[Y]\).

## Main statement

`ProductHomCommutesOfFactorsStatement`: let \(0<r\le s\le 2r\) and
\(0<n\le m\le 2n\), let \(T\) be weakly induced over \(F\) and \(T'\) over
\(L\), and let \(\varphi\) at \((r,s)\) for \(B,x\) and \(\psi\) at \((n,m)\) for
\(C,y\) be the specified product comparisons. Let
\(P\colon H(K_F)\to H'(K_L)\) be a group homomorphism and
\(d\colon\operatorname{Lie}(H)\to\operatorname{Lie}(H')\) an additive map.
Assume:

- \(P(J_{x,r})\subseteq J_{y,n}\), \(d(\mathfrak g_{x,r})\subseteq
  \mathfrak g_{y,n}\) and \(d(\mathfrak g_{x,s})\subseteq\mathfrak g_{y,m}\);
- there are a group homomorphism \(P_T\colon T(K_F)\to T'(K_L)\) and an
  additive map \(d_T\colon\operatorname{Lie}(T)\to\operatorname{Lie}(T')\)
  with \(P\circ j=j'\circ P_T\) on points and
  \(d\circ dj=dj'\circ d_T\) on tangent vectors, such that
  \(P_T(T_r)\subseteq T'_n\), \(d_T(\mathfrak t_r)\subseteq\mathfrak t'_n\),
  and the weakly induced torus comparisons at \((r,s)\) and \((n,m)\) commute
  with \((P_T,d_T)\);
- there is a map \(\sigma\) from the indivisible roots of \(B\) to those of
  \(C\) such that, for every indivisible root \(a\),
  \(P(U_{a,x,r})\subseteq U_{\sigma a,y,n}\),
  \(d(\mathfrak u_{a,x,r})\subseteq\mathfrak u_{\sigma a,y,n}\), and every
  pair of specified root-block comparisons for \(a\) at \((r,s)\) and for
  \(\sigma a\) at \((n,m)\) commutes with \((P,d)\).

Then `MoyPrasadHom.Commutes P d φ ψ` holds. The theorem
`productHomCommutesOfFactors` proves the statement for every universe `u`.

## Further declarations

- `MaximalUnramified.BuildingData.commutes_of_representatives`: under the
  first assumption, the square holds as soon as every \(g\in J_{x,r}\) in the
  torus image or in an indivisible root block has representatives
  \(X\in\mathfrak g_{x,r}\) and \(Y\in\mathfrak g_{y,n}\) with \(Y=d(X)\),
  \(\varphi(g)=[X]\) and \(\psi(P g)=[Y]\).
- `MaximalUnramified.BuildingData.torus_representatives_of_square`: such
  representatives on the torus image, from the torus assumptions.
- `MaximalUnramified.BuildingData.root_representatives_of_square`: such
  representatives on the root block of \(a\), from the root assumptions for
  \(a\) and \(\sigma a\).
- `MaximalUnramified.BuildingData.productHom_commutes_of_factors`: the main
  statement in section form.

## Proof

*Generators.* By the Library's `MoyPrasadHom.commutes_iff_comp_eq` (module
`KPMoyPrasadComparisonSquares`), the square is the equality of two
homomorphisms from \(J_{x,r}\) to
\(\mathfrak g_{y,n}/\mathfrak g_{y,m}\): \(\psi\) after \(P\), and the map of
Lie quotients induced by \(d\) after \(\varphi\). The depth group is generated
by the torus image and the indivisible root blocks, so two homomorphisms that
agree there are equal (`minimalCongruentMoyPrasad_hom_ext`, module
`KPMoyPrasadProductGeneration`). At a generator with compatible
representatives both homomorphisms give \([Y]=[d(X)]\).

*Torus image.* For \(g=j(z)\) with \(z\in T_r\), choose \(A\in\mathfrak t_r\)
with \(\tau(z)=[A]\) for the torus comparison \(\tau\). The torus square gives
\(\tau'(P_T z)=[d_T A]\). The torus clauses of the two product comparisons
give \(\varphi(g)=[dj(A)]\) and \(\psi(j'(P_T z))=[dj'(d_T A)]\), and
\(P g=j'(P_T z)\), \(dj'(d_T A)=d(dj(A))\) by the compatibilities. The torus
Lie lattices lie in the depth Lie lattices
(`minimalCongruentTorusLie_le_moyPrasadDepthLie`).

*Root blocks.* The product comparisons restrict on the blocks of \(a\) and
\(\sigma a\) to specified root-block comparisons \(\rho\) and \(\rho'\). For
\(g\in U_{a,x,r}\) choose \(Z\in\mathfrak u_{a,x,r}\) with \(\rho(g)=[Z]\). The
root square gives \(\rho'(P g)=[d Z]\), and the restriction squares give
\(\varphi(g)=[Z]\) and \(\psi(P g)=[d Z]\); the block lattices lie in the
depth lattices.

## Sources

The product comparison is the one of Kaletha–Prasad, *Bruhat–Tits Theory: A
New Approach* (2023), §13.5, built from the torus comparison of Proposition
B.6.9 and the root-block comparisons. The depth group is generated by the
torus and root factors (Proposition 7.3.12(5)). The statement here compares
product comparisons over two different fields along arbitrary point and
tangent maps. It is not in the book. It is derived from this generation and
from the definition of the product comparison, following the Library's
same-group argument `commutes_of_product_representatives` (module
`KPMoyPrasadMatchedProduct`).
