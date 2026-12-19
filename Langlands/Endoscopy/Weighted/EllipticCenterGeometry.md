# Fixed centres at a common elliptic parameter

`EllipticCenterGeometryStatement` connects the real and complex diagrams of J.-L. Waldspurger, *À propos du lemme fondamental pondéré tordu*, §6.3, pp. 159–169 (`waldspurger-2009-twisted-weighted-fl`, SHA-256 `dd496bd6ad951eae5585496abe3d46ecff353f4ba1888c4400ac5ad39cc9a647`). The inputs describe the groups and their real spaces. The output gives the compatibility tests, the fixed centre products and the identifications used when passing from (16) to (17)–(20).

## Geometric data

`EllipticCenterGeometry D K B Γ X` uses the complex dual groups of based data. The tori indexed by $D,K,B$ have character lattices $Y_D,Y_K,Y_B$. They are the original torus, the barred torus and its quotient by the centre of the ambient barred dual group. The lattice maps $i:Y_K\to Y_D$ and $j:Y_B\to Y_K$ give the two projections, so that `f` is $i\circ j$ and `a` restricts real homomorphisms along this composite.

* The twisted family and all the ordinary barred families are `PlacedInduction` data. These use the connected centralizers in the complex dual groups, with a separate pinned action for each group. The two conventions for comparison centres are `Twisted` and `Ordinary` of `EllipticLiftCenters`. The pairs of Levi and ambient fixed centres have standard Levi presentations.
* For $M'_\epsilon$ and $L^\epsilon$ only the maximal tori are placed. The coroot systems are subsystems of those of $M'$ and $G[s']$ respectively, and the respective actions agree modulo coroot lattices as in `DualTorusPlacement`. The two epsilon fixed centres also have a standard Levi presentation.
* The injective linear map $h$ identifies the spaces in (4) with directions of the specified fixed centres. In particular $\mathfrak a_R$ has both the epsilon base description and, after restriction along $i$, the barred base description. Each `BarredProjection` retains the two centres before and after the adjoint quotient. `LeviCentralizerSpaces X C.a` supplies the coroot descriptions of the two centralizer operations (5) and (7), including the comparison of their real spaces in the barred adjoint coordinates. The statement takes these identifications as hypotheses.

## Conclusions

The assertions `X.Compatible` and `X.CenterProduct` give the hypotheses of `EllipticParametersStatement` for (13) and (14). The three surjections of (15) hold whenever the barred determinant is nonzero. At every common parameter the conclusion provides a single `FixedCenterDiagram` with `RealizesCenters` for the actual fixed epsilon centres `C.Z`. Thus both expansions in `CommonDescentStatement` use the subgroups of this same diagram.

The additional fields of `Realizes` identify the projection, the connected twist-fixed torus, the fixed centre of $M'_\epsilon$ and the identity components $V,T_0,U$ of the respective fixed centres of $M',M'_\epsilon,L^\epsilon$. The two component indices for $V,U$ are finite. The diagram includes (18), $T_0=VU$, coming from the sum of the real spaces of $M'$ and $L^\epsilon$ at a common parameter. The pullback defining $P$ in (17) uses the full fixed induced barred centre as in `FixedCenterIndices`. No equality of the two descent sums or of their summands enters the assumptions.
