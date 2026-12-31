# Nonsplit descent in the two isotropic coordinates of the binary plane

`PrincipalCuts.NonsplitWingStatement` supplies the `NonsplitCoordinates`
input of `NonsplitNormChambersStatement` for the group scheme of
`EvenOrthogonal.MatrixModel`. This is an internal construction from the
Library's matrix realization of the special orthogonal group. It concerns
the missing middle-cut labels in the principal specialization of Xu's
relevance condition, described in `LocalPrincipalNonsplitNorm` and
`LocalPrincipalSigns`.

Let $F$ be a complete nontrivially normed ultrametric field of
characteristic zero. Use an algebraic closure $K$ with a norm extending
that of $F$ and an $F$-algebra embedding $e$ of the geometric point field
`AlgebraicClosure F` into $K$. For $m\geq 0$ and $d\in F^\times$, the
scheme `scheme m d` has the defining form of dimension $2m+2$ whose
middle plane has diagonal coefficients $2,-2d$. `evenGeometricMatrix`
takes the geometric point as a relative test point, applies the matrix
representation of `EvenOrthogonalScheme`, evaluates the global sections
of the spectrum of the geometric point field and applies $e$ entrywise.

Assume $d$ is nonsquare, and choose either nonzero $r\in K$ with
$r^2=d$ in $K$. Let $B$ be `wingBasis m r hr`, the identity away from
the middle plane, sending its coordinates $u,v$ to
$((u+v)/2,(u-v)/(2r))$. The assertion realizes `NonsplitCoordinates`
with representation $x\mapsto B^{-1}\,\mathrm{evenGeometricMatrix}(x)B$.
The matrix changing the coordinates for descent is the permutation
matrix interchanging the two middle positions. The norm-preserving field
map sends $r$ to $-r$. Thus the descent relation in those coordinates
is available on every rational point, including for the binary group
$m=0$. The choice of norm chart and the matching of torus diagonals in
`NonsplitNormChambersStatement` remain separate inputs.
