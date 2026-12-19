# The two indices in character coordinates

`PlacedDescentCoefficientStatement` applies to `DescentCorootData`
and a `FixedCenterDiagram` $P$ on the corresponding two complex dual
tori. The unbarred placements need only be defined on the tori.
The statement identifies $P.M_\epsilon,P.L_\epsilon,P.\mathrm{barLs}$
with the three placed fixed centres, the map of tori with the projection
defined by $f$, and $T_0,U$ with the identity components of the first
two fixed centres. These identifications are hypotheses, as are the
nonzero indices of $V$ in $M'$, of the barred Levi centre in the
barred induced centre, and the nonzero fibre index. The remaining
component index $[L^\epsilon:U]$ is finite by the fixed-centre
character equations and saturation. The argument uses a common
nonzero real Jacobian $d$.

For each such diagram `DescentCoefficientInputs` gives the following
conclusions. The two systems have a `SimpleCorootMatching` on a finite
type. The sum of the two integral character images embeds in the
second rational cocharacter space modulo `M.relations`, taking
$S_1,S_2$ onto `M.S₁`, `M.S₂` respectively.

Let $e$ be evaluation from the complex points of the character lattice
of $T_0$, and $K=e^{-1}(U)$. Evaluation is injective with image $T_0$,
and carries $K$ onto $U$. It takes $S_1^\perp$ onto the unbarred
intersection $P.B$ and $S_2^\perp$ onto the barred inverse image
intersected with $T_0$, namely $P.A$. The statement includes the
inclusions of $K$ in both annihilators and the equalities of finite indices
$$
[S_1^\perp:K]=[P.B:U],\qquad [S_2^\perp:K]=[P.A:U].
$$
Finally $c_J(d)\ne0$ and
$$
\frac{c_I(d)}{c_J(d)}
=[S_2^\perp:K]^{-1}[S_1^\perp:K].
$$
The right side is the real image of the rational `dualIndexRatio`.
This supplies the inputs to `DescentCoefficientStatement` in the
order of (20). The equality of the original Jacobians and the
construction of the placed diagram are separate geometric questions.

The statement combines the character interpretation of the two
intersections with (17), (19) and (20) of Waldspurger, §6.3 pp. 164–170,
and the description of the projected lattices on p. 171
(`waldspurger-2009-twisted-weighted-fl`, SHA-256
`dd496bd6ad951eae5585496abe3d46ecff353f4ba1888c4400ac5ad39cc9a647`).
The passage to a ratio of lattice indices on p. 171 is subject to the
inversion in *Errata*, §1 p. 1 (`waldspurger-2009-errata-pondere-tordu`,
SHA-256 `a5916708894940f736f7d72b021edac23a0c3e2a255d3c2decc5fcd2924fb2d3`).
Here the ratio still uses the annihilator indices.
