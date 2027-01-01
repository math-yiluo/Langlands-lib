# Strict levels and twisted conjugacy on compact translates

`PrincipalCuts.Descent.blockChamber` proves `BlockChamberStatement` by combining `BlockShape.blockRay` and `ParabolicChart.contractingJacobian`. The result `blockChamber_of_estimates` makes the dependence on those two estimates explicit.

## Principal levels

`BlockLevels.filtration` takes the inverse images of the matrix levels of depths $d+j$. Their nesting and normality follow from the general linear principal level lemmas, and cofinality follows from the topological embedding. The given factorization and stability supply the corresponding properties for the inverse images. The upper estimate acts on the upper radical directly. The lower estimate acts on the inverse twist of a lower radical element, which remains in the same level. The intersection of the opposite radical with the parabolic is trivial by comparing entries on and off the diagonal blocks. Normalization of the upper radical and its trivial intersection with the Levi follow by pulling back the general linear assertions.

## The twisted norm and the Jacobian

For the included representative $s$, put $D(s)=s\theta(s)$. The chart actions identify the Levi and ambient twists on the Levi. Applying the involution twice gives
\[
 y^{-1}s\theta(y)=t \quad\Longrightarrow\quad D(s)y=yD(t).
\]
The translates have norm equal to the square of the central translating element times the original norm. The latter norms range over a compact Levi set by continuity of the chart actions. `BlockLevels.eventual` applies the matrix estimate to the original compact image with the original scalars and to the compact norm image with the squared scalars. The first application yields both level bounds. The second places every twisted conjugator in the Levi and contracts the upper radical by ordinary conjugation with the norm.

The square of the twisted adjoint action at $s$ is conjugation by $D(s)$. This proves convergence of even iterates to the identity, and the same argument started one step later proves convergence of odd iterates. The intersection of the initial level with the radical is compact open and stable by the one-step bound. This proves `Contracts` and gives the hypotheses of `contractingJacobian`. The embedding in the general linear group supplies second countability.

## Cosets

For representatives $m,h$ with $m h^{-1}$ in the Levi level, the adjoint actions at $zm$ and $zh$ differ by conjugation by the inclusion of $m h^{-1}$, since $z$ is central. This conjugation preserves the initial level. Hence the two adjoint maps have identical preimages of its intersection with the radical. The chart modulus formulas applied to this set of finite positive Haar measure give equality of the half moduli.

A left level perturbation of a translated test representative in the Levi lies in the translated cover. Thus the conjugator assertion proves `LeviDescent` there. On the whole translated cover it also gives conjugacy in Levi coordinates by injectivity and equivariance of the chart. These results give the two parts of `OnRay`.
