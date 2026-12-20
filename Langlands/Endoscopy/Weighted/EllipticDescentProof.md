# Common elliptic parameters through the index ratio: proof

This module proves `EllipticDescentStatement` from `Langlands.Endoscopy.Weighted.EllipticDescent`, the change of parameters and the two coefficient calculations of J.-L. Waldspurger, *À propos du lemme fondamental pondéré tordu*, Math. Ann. 343 (2009), §6.3, pp. 159–170, through (20) (`waldspurger-2009-twisted-weighted-fl`). The theorem `ellipticDescent` proves the statement for all data. It applies `ellipticDescent_of`, which derives the statement from four results on the same data:

* `NonstandardCentralizersStatement` (proved as `nonstandardCentralizers`), which turns the root descriptions of `NonstandardCentralizers` into the Levi space data `LeviCentralizerSpaces X C.a`;
* `EllipticCenterGeometryStatement` (proved as `ellipticCenterGeometry`), which gives from those spaces the conditions `X.Compatible` and `X.CenterProduct`, the surjections (15) at every barred Levi with nonzero Jacobian, and a `FixedCenterDiagram` realized at every common pair;
* `DiagramLeviTransferStatement` (proved as `diagramLeviTransfer`), which gives a standard Levi transfer for the diagram data of each `SelectedLeviDiagram`;
* `PlacedDescentCoefficientStatement` (proved as `placedDescentCoefficient`), which gives `DescentCoefficientInputs` for a fixed centre diagram placed on the given coroot data.

The remaining inputs are proved results of the Library: `ellipticParameters`, `fixedCenterIndices`, `realDualTorus`, `leviCenterProduct`, `ellipticLiftCenters` and the lemmas `fiberIndex_eq`, `barredIndex_ne_zero`, `cI_eq` and `cJ_eq` of `EllipticDiagram.RealizesCenters` in `CommonDescentProof`.

## Annihilators

The lemma `latticeAnnihilator_sup` of `NonstandardCentralizersProof` identifies the annihilator of a sum of character groups with the intersection of the annihilators. This module proves `comap_dualProjection_latticeAnnihilator`, which identifies the inverse image of an annihilator under restriction of characters along `f` with the annihilator of the image of the character group. Hence intersections and inverse images of subgroups cut out by characters are again cut out by characters (`IsTorusKernel.inf`, `IsTorusKernel.comap`).

## The fibre index

`ellipticParameters` computes the cardinality of each fibre of `X.eI` as the `fiberIndex` of the projection, but it shows that this index is nonzero only when the epsilon parameter set is finite. The theorem `fiberIndex_ne_zero_of` proves it directly at every barred Levi $L$ with $a_M\cap a_L=a_G$.

The fibre index is the relative index of $R=Z_G$, the fixed ambient centre of the twisted group, in $S=\tau^{-1}(\bar Z_L)\cap Z_M$, where $Z_M$ is the fixed Levi centre and $\bar Z_L$ the fixed ambient centre of the barred group. The map $\tau$ is restriction of characters along the composite $f=i\circ j$ (`EllipticCenterGeometry.proj_τ` of `EllipticCenterGeometryProof`). By `leviCenterProduct` applied to the two standard Levi presentations of `EllipticCenterGeometry`, the groups $Z_G$, $Z_M$ and $\bar Z_L$ are cut out by characters, hence so is $S$. By the last clause of `RealDualTorusStatement` it suffices to show that every real direction $v$ of $S$ is a direction of $Z_G$.

* Since $S\le Z_M$, $v$ is a direction of $Z_M$. These are the directions of $M'$ (`ellipticLiftCenters` for the twisted induction), which form the image of $a_M$ under $h$ (`EllipticCenterGeometry.levi`). So $v=h(x)$ with $x\in a_M$.
* A character $y$ of the barred torus trivial on $\bar Z_L$ gives the character $f(y)$ trivial on $S$, so $a(x)=v\circ f$ is a direction of $\bar Z_L$. These directions form the image of $a_L$ under $a$ (`EllipticCenterGeometry.directions_barred_fixedG`, from the fields `targetL`, `barredSpace` and `BarredProjection.restrictL`). So $a(x)=a(x')$ with $x'\in a_L$.
* The field `barSpace` of `NonstandardCentralizers` describes $a_L$ inside $a_R$ by the vanishing of the coroots in `barRoots L` after $a$. As $x\in a_M\subseteq a_R$ and $a(x)=a(x')$, the vector $x$ satisfies these equations, so $x\in a_L$. Therefore $x\in a_M\cap a_L=a_G$, and $v=h(x)$ is a direction of $Z_G$ by `EllipticCenterGeometry.ambient`.

## Coefficients

At a common pair $x$ with realized diagram $P$, `SelectedLeviDiagram.coefficients_of` proves `Coefficients`. The equality of the two Jacobians and the fibre cardinality come from `ellipticParameters`. The formulas for $c_I$ and $c_J$ are `RealizesCenters.cI_eq` and `RealizesCenters.cJ_eq`, after rewriting the Jacobian. The hypotheses of `fixedCenterIndices` are the finiteness fields of `EllipticCenterGeometry.Realizes`, the barred index (nonzero by condition (10) in the definition of the common set) and the fibre index above. It gives the finite stable correction index, the expressions of $c_I(d)$ and $c_J(d)$ through the common factor, and the ratio $[A:U]^{-1}[B:U]$ for the nonzero Jacobian $d$.

For the last clause, `DiagramLeviTransferStatement` applied to the torus maps and the Levi data of the selected diagram gives a `DiagramLeviTransfer` $W$. The definition `SelectedLeviDiagram.corootData` assembles `DescentCorootData` from the fields of the selected diagram. Its cocharacter maps are the given $u,v,e_1,e_2$. The identities `quotient` and `projection` turn the compatibilities on the diagram quotient into those on the placement of $M_\epsilon$. The first action and the first Levi are those of $W$, and the pullback identity is `IsDiagramIsogeny.project` for the isogeny of $W$. `PlacedDescentCoefficientStatement` for these coroot data then applies to $P$. Its hypotheses on the fixed centres, the projection, the neutral components and the finite indices are fields of `Realizes`; the barred induced centre is the fixed centre of the induced placed group by `PlacedInduction.fixGs`.

## Assembly

`ellipticDescent_of` obtains the Levi space data, then the compatible diagram, the centre product, the surjections and the realized diagrams, and applies `ellipticParameters`. The splitting criteria, the surjections and the equality of Jacobians are taken from there. Each fibre index is nonzero by `fiberIndex_ne_zero_of`, since a nonzero barred Jacobian gives $a_M\cap a_L=a_G$ by `ellipticParameters`. The same theorem, transported by `RealizesCenters.fiberIndex_eq`, supplies the fibre index hypothesis of `coefficients_of` at each common pair.

The theorem `ellipticDescent` supplies the four hypotheses of `ellipticDescent_of` by the theorems `nonstandardCentralizers`, `ellipticCenterGeometry`, `diagramLeviTransfer` (with the barred datum as its third argument) and `placedDescentCoefficient`.
