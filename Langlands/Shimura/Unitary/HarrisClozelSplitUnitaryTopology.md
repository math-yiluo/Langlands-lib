# The unitary point topology at a split place

Let \(F/E\) be a CM extension of a totally real number field, let `D : CentralSimpleUnitaryData E F A n` be a central simple \(F\)-algebra \(A\) of dimension \(n^2\) with an involution \(\sigma\) of the second kind, and let \(v\) be a finite place of \(E\) that splits in \(F\) (`FiniteUnitary.IsSplitPlace E F v`). Fix a place \(w\) of \(F\) above \(v\), and let \(w'\) be its conjugate (`conjFinitePlace E w`). The module `HarrisClozelSplitUnitaryPoints` defines a group isomorphism `splitUnitaryLocalPointsEquiv D v w hsplit`,
\[U(E_v)\;\cong\;(F_w\otimes_F A)^\times,\]
from the points of the unitary group scheme `D.totallyRealUnitaryGroupScheme` over \(E_v\) to the points of the division group `divisionGroup` of \(A\) over \(F_w\). It projects a unitary element of \(E_v\otimes_E A\) to its factor at \(w\). This module proves that it is a homeomorphism. Both sides carry the canonical point topologies (`PlaceGroupPoints.topologicalSpace`). It then transports test functions along it.

## Declarations

In the namespace `Langlands.Shimura.HarrisClozel`.

- `splitUnitaryLocalPointsContinuousEquiv D v w hsplit`: the isomorphism of topological groups between `PlaceGroupPoints E D.totallyRealUnitaryGroupScheme (.inr v)` and `PlaceGroupPoints F divisionGroup (.inr w)`.
- `splitUnitaryLocalPointsContinuousEquiv_apply`: its underlying map is `splitUnitaryLocalPointsEquiv D v w hsplit`, by definition.
- `splitUnitaryLocalTest D v w hsplit`: the \(\mathbb C\)-linear isomorphism between the Schwartz–Bruhat functions on the division group points at \(w\) and those on the unitary points at \(v\), given by pullback along the homeomorphism above (`Hecke.TestFunction.pullback`).
- `splitUnitaryLocalTest_apply`: the transported function at \(x\) is the original function at the image of \(x\) under `splitUnitaryLocalPointsEquiv`.

## Proof

Give \(E_v\otimes_E A\) its \(E_v\)-module topology and each \(F_u\otimes_F A\), for \(u\) above \(v\), its \(F_u\)-module topology. The module `HarrisClozelPlaceTensorTopology` (`PlaceTensor.placeUnitsContinuousEquiv`) identifies \((E_v\otimes_E A)^\times\) with \(\prod_{u\mid v}(F_u\otimes_F A)^\times\) as topological groups. The Library's `FiniteAlgebraUnits.affinePointsContinuousEquiv` identifies each factor with the division group points at \(u\). Because \(v\) splits, the places above \(v\) are exactly \(w\neq w'\) (`FiniteUnitary.splitPlaceConjugatePair`). A product over a two-element index set is homeomorphic to the product of its two factors: the inverse map is \((a,b)\mapsto \mathrm{mulSingle}_w(a)\cdot\mathrm{mulSingle}_{w'}(b)\), continuous because `Pi.mulSingle` is (`continuous_mulSingle`). The composite is a topological group isomorphism \(e\) from \((E_v\otimes_E A)^\times\) to \(G_w\times G_{w'}\), where \(G_u\) denotes the division group points at \(u\). Its underlying map is `splitFactorPoints` of `HarrisClozelSplitUnitaryPoints`.

Write \(c : G_{w'}\to G_w\) for the Library's continuous conjugate-place isomorphism `divisionLocalInvolutionContinuous D w` (in `HarrisClozelSplitOrbital`), the local component of Clozel's involution. The theorems `splitFactorPoints_involution_fst` and `_snd` of `HarrisClozelSplitUnitaryPoints` express the map \(y\mapsto\sigma(y)^{-1}\) in these coordinates: it sends \((a,b)\) to \((c(b),c^{-1}(a))\). A unit \(y\) is unitary exactly when \(\sigma(y)^{-1}=y\). In the coordinates of \(e\) the unitary group is therefore the graph \(\{(a,c^{-1}(a))\}\).

The module `HarrisUnitaryPointTopology` identifies the unitary scheme points over \(E_v\) with this unitary subgroup, with its subspace topology (`unitaryAffinePointsContinuousEquiv`).

- The map `splitUnitaryLocalPointsEquiv` is the first coordinate of \(e\) applied to the unitary element, so it is continuous.
- Its inverse sends \(a\) to the unitary point corresponding to \(e^{-1}(a,c^{-1}(a))\). The map \(a\mapsto(a,c^{-1}(a))\) is continuous, and so is \(e^{-1}\), so the inverse is continuous.

## Source

Clozel, *Représentations galoisiennes associées aux représentations automorphes autoduales de \(\mathrm{GL}(n)\)*, Publications mathématiques de l'IHÉS 73 (1991), registered as `clozel-1991-selfdual-galois`. Clozel writes \(F\) for the totally real field and \(F_c\) for the CM field.

- §4.4, printed p. 128: at a split finite place \(v\in S\) with places \(w',w''\) of \(F_c\) above it, Clozel takes \(\varphi_v=\varphi_{w'}\otimes\varphi_{w''}\) and \(f_v=\varphi_{w'}*\varphi_{w''}\), a convolution product on one factor, as associated functions. `splitUnitaryLocalTest` carries such a function on the division group at the chosen place to a compactly supported smooth function on the local unitary group \(U(F_v)\).

The topological statement itself is implicit in Clozel's text. It is derived here from the topological comparisons of the completed tensor factors, the finite-algebra unit charts and the unitary scheme points.
