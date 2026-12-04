# Topology of the completed tensor factors

Let \(F/E\) be a finite extension of number fields, \(A\) a finite-dimensional \(F\)-algebra that is also an \(E\)-algebra through \(F\) (`IsScalarTower E F A`), and \(v\) a finite place of \(E\). The Library's `PlaceTensor.placeTensorEquiv v A` is the ring isomorphism
\[E_v\otimes_E A\;\cong\;\prod_{w\mid v}F_w\otimes_F A\]
over the finite places \(w\) of \(F\) above \(v\) (`FinitePlacesAbove F v`), and `PlaceTensor.placeUnitsEquiv v A` is its restriction to unit groups. This module proves that both are homeomorphisms when \(E_v\otimes_E A\) carries the \(E_v\)-module topology and each \(F_w\otimes_F A\) carries the \(F_w\)-module topology (`moduleTopology`), and the unit groups carry the units topology.

## Declarations

In the namespace `Langlands.Shimura.PlaceTensor`. The two module topologies above are fixed in the types of the declarations.

- `placeTensorHomeomorph v`: the homeomorphism \(E_v\otimes_E A\cong\prod_{w\mid v}F_w\otimes_F A\).
- `placeTensorHomeomorph_apply v x`: its underlying map is `placeTensorEquiv v A`, by definition.
- `placeUnitsContinuousEquiv v`: the isomorphism of topological groups
  \[(E_v\otimes_E A)^\times\;\cong\;\prod_{w\mid v}(F_w\otimes_F A)^\times,\]
  whose underlying group isomorphism is `placeUnitsEquiv v A`.

## Proof

Let \(E_v\) act on \(F_w\otimes_F A\) through the completion map \(E_v\to F_w\) (`FiniteExtension.completionMap`), and on the product componentwise. On a pure tensor \(s\otimes a\) the \(w\)-component of `placeTensorEquiv` is the image of \(s\) in \(F_w\) tensored with \(a\) (`placeTensorEquiv_tmul`), so `placeTensorEquiv` is \(E_v\)-linear, first on pure tensors and then by additivity.

The completion map is continuous (`FiniteExtension.continuous_completionMap`), so each factor \(F_w\otimes_F A\) is a topological \(E_v\)-module: scalar multiplication by \(E_v\) is scalar multiplication by \(F_w\) precomposed with a continuous map. Each factor is a topological additive group because it carries a module topology. It is Hausdorff because, in a basis of \(A\) over \(F\), the Library's `AlgebraInvolution.coordinateEquiv` identifies it with \(F_w^n\) through a continuous linear equivalence. The product is therefore a Hausdorff topological \(E_v\)-vector space, finite-dimensional because it is linearly isomorphic to \(E_v\otimes_E A\) and \(A\) is finite-dimensional over \(E\). Over the complete nontrivially normed field \(E_v\), the Library's `linearEquivHomeomorph` (in `HarrisSplitPrimeFactorLevels`) shows that an \(E_v\)-linear isomorphism from a module with the module topology onto such a space is a homeomorphism. This gives `placeTensorHomeomorph`.

For the units, the units topology is induced by the pair \(u\mapsto(u,u^{-1})\). The components of `placeUnitsEquiv` and of its inverse on values and on inverse values are `placeTensorHomeomorph` and its inverse composed with evaluation and coordinate projections, so they are continuous. On inverse values of the inverse map, this uses that `placeUnitsEquiv` is a group homomorphism.

## Source

Clozel, *Représentations galoisiennes associées aux représentations automorphes autoduales de \(\mathrm{GL}(n)\)*, Publications mathématiques de l'IHÉS 73 (1991), registered as `clozel-1991-selfdual-galois`. Clozel writes \(F\) for the totally real field and \(F_c\) for the CM field.

- §4.4, printed p. 128: at a split finite place \(v\) with places \(w',w''\) of the CM field above it, Clozel takes \(\varphi_v=\varphi_{w'}\otimes\varphi_{w''}\) on the group obtained by base change, a test function on the product of the two local factors. `placeUnitsContinuousEquiv` identifies the local points over \(E_v\), with their topology, with that product, so that functions on the product transfer to functions on the local points.

The topological statement itself is implicit in Clozel's text and is proved here from the uniqueness of the finite-dimensional module topology.
