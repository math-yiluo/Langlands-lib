# The parameters of individual descent

`DescentDiagram` records the geometric data used in Mœglin and Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, II.1.14(3)–(5),
pp. 235–237. `T` and `U l` index finite lists of effective parameters at the
ambient space and the Levi space $l$. The projection of parameters and the
ellipticity predicates are those of `LeviProjection`. The diagram uses these
finite sets after discarding zero terms, with the full fibers retained over
elliptic Levi parameters for which $d$ is nonzero. Nonelliptic labels may
also be included.

* The original split spaces are `G`, `M`, `R` and `L l`. The ambient endoscopic
  space `P t` contains `G`, with equality exactly at elliptic parameters. It
  lies in `M` and in each `L l` with elliptic projection.
* `m` and `r` are the two source indices in II.1.12. The groups `G'`, `M'`,
  `L'` give the denominator of the stable coefficient. For a nonzero $d$ and
  elliptic projection, `centers` requires a `DescentCenters` diagram realizing
  the indices and a bijection from the fiber to the projection kernel.
  The latter is the coordinate identification given by translating by a lift.
  `lifts` asserts existence of a lift for each such Levi parameter.
* `e` uses the common split coordinates of the elliptic pair. `terms` sums
  the stable descent expression at one ambient parameter, omitting
  nonelliptic projections. Only its values at elliptic ambient parameters
  enter the formula. `Matches` compares the indices and ellipticity tests to
  the matrix data of the transfers.

These requirements specify the output of the geometric identifications on
pp. 235–237. Constructing these identifications from group data is separate.
