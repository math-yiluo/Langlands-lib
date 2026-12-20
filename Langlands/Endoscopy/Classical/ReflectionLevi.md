# Parameters in the classical Levi

The group $\Gamma$ can include the Deligne and Arthur factors. The
quadratic characters and the subgroup of index two used here come from
the Weil projection in those applications.

## Unitary groups

`Unitary.pinned` uses the signed antidiagonal $J_n$ of
`Shimura.KottwitzDual`. Its transpose equals $(-1)^{n+1}J_n$ by the
formulas for its square and inverse, with the zero-dimensional case by
empty indices. Thus `theta_pinned` identifies the conjugation in
`ReflectionUnitary` with `Parameter.UnitaryExtension.theta`.

Take a lift $c$ of the nonidentity coset of $H$ and a representation
$\rho$ of $H$. Set $g(x)=\rho(x)$ on $H$ and $g(x)=\rho(xc^{-1})$
elsewhere. The two GL coordinates are $g(x),g(cx)$. The coset product
formulas `outer_in` and `outer_out` give the exchange rule. Combining
these with any section of the residual L-group yields `ofSection`.
The first and middle restrictions are exactly $\rho$ and the restriction
of that section. Consequently `Unitary.Cocycle.split_action` applies with
these two parameters, including nontrivial action on the other coset.

## Isometry groups

`Form.Standard` is the standard parameter $m$ as an isometry of the
residual form with prescribed determinant $\eta$. For the split groups use
the trivial character. For an even orthogonal group take the discriminant
character. For any isometric lift $d$ with the same determinant, the left
component $m(x)d(x)^{-1}$ is a determinant-one isometry and obeys the
cocycle law for conjugation by $d$. `diagram_action` factors the action
as the action of $d$ followed by the connected Levi action. In particular
an outer action survives on the mixed coordinate through the full $m$.

For any stable residual refinement, `Form.Standard.dualRep` uses the
actual inverse conjugations on the quotient. Its group law follows from
`Form.intertwine` and the multiplication law in grade coordinates.
`Form.Standard.split_action` gives trivial induction of the rectangular
term and $Z\mapsto gZg^t$ on $Z^t=-\epsilon Z$. The dual symplectic
form for odd special orthogonal groups gives the symmetric square.
The dual orthogonal forms for symplectic and even orthogonal groups give
the exterior square. `Family.formSign` records the form choices, with
`Family.pinned_sign` for the two unitary dimensions and `Family.square_signs`
for all six cases. Empty blocks are allowed throughout.

## Source

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations
and co-tempered A-packets of classical groups*, arXiv:2410.13504v3,
`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
See §1.5 pp. 19–20 for the dual groups and characters, §1.7 p. 25 for
the quotient, §2.2 pp. 39–40 and A.5 pp. 147–148 for the factors, and
A.3 pp. 140–141 for the form convention. The coset reconstruction and
the determinant-one factorization are elementary calculations in these
coordinates.
