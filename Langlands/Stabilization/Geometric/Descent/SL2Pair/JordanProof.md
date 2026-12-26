# The quarter turn and the transvection in SL₂ × SL₂: proof of the Jordan properties

The theorem `Langlands.Stabilization.Geometric.Descent.SL2Pair.jordan` proves
`Langlands.Stabilization.Geometric.Descent.SL2Pair.JordanStatement.{u}` (module
`Langlands.Stabilization.Geometric.Descent.SL2Pair.Jordan`). Its type is exactly that
proposition at the universe parameter `u`. It adds no hypotheses, and its Lean proof
uses only the axioms `propext`, `Classical.choice` and `Quot.sound`.

Notation follows the statement's page: $G=\mathrm{SL}_2\times\mathrm{SL}_2$ is
`group k = factor k ⊗ factor k`, `coordinates` identifies $G(R)$ with
$\mathrm{SL}_2(R)\times\mathrm{SL}_2(R)$, and

$$
t=\begin{pmatrix}0&1\\-1&0\end{pmatrix},\quad
v=\begin{pmatrix}1&1\\0&1\end{pmatrix},\quad
c=(t,1),\quad u=(1,v),\quad \gamma=(t,v).
$$

All auxiliary declarations are in the namespace
`Langlands.Stabilization.Geometric.Descent.SL2Pair`. The module sets only
`autoImplicit false`.

## Matrix identities over a commutative ring

* `rotation_pow_four`: $t^4=1$ in $\mathrm{SL}_2(R)$, by computing the four entries
  of the fourth power of the matrix.
* `rotation_mul_shear_ne`: if $R$ is nontrivial, $tv\ne vt$. The upper left entries
  are $0$ and $-1$.
* `shear_ne_one`: if $R$ is nontrivial, $v\ne 1$, because its upper right entry is $1$.

## Group identities in $G(R)$

`coordinates` is a multiplicative equivalence. `coordinates_c`, `coordinates_u` and
`coordinates_gamma` record that it sends $c,u,\gamma$ to $(t,1)$, $(1,v)$ and $(t,v)$.
Each identity below is checked after applying `coordinates`, where multiplication is
componentwise.

* `c_mul_u`: $cu=\gamma$, since $(t,1)(1,v)=(t,v)$.
* `commute_c_u`: $cu=uc$, since both sides have coordinates $(t,v)$.
* `c_pow_four`: $c^4=1$, from $t^4=1$.
* `c_not_mem_center`: if $R$ is nontrivial, $c$ is not in the center of $G(R)$. If it
  were, it would commute with the section with coordinates $(v,1)$. The first
  coordinates would give $vt=tv$, contradicting `rotation_mul_shear_ne`.
* `u_ne_one`: if $R$ is nontrivial, $u\ne 1$, because its second coordinate $v$ is
  not $1$.

## The root group through $u$

`secondRoot R` is the composite of `SpecialLinear.BinaryRoot.upperMap` (the upper
additive root homomorphism from the one-dimensional vector group into
$\mathrm{SL}_2$) with `prodInr`, the inclusion $y\mapsto(1,y)$ of the second factor
of $G$. By `SpecialLinear.BinaryRoot.exists_rational_rootPoint` there is a section
$x$ of the vector group whose image under `upperMap` has matrix $v$.
`exists_secondRoot_eq_u` shows that its image under `secondRoot R` is $u$. On
sections, `prodInr` is `inrPoints`, that is $y\mapsto(1,y)$ in the product
coordinates. Applying `rationalMatrixEquiv` in each factor then gives coordinates
$(1,v)$.

## Over a field $k$

* `isSemisimple_group`: $G$ is semisimple. `SpecialLinear.isSimplyConnected (Fin 2) k`
  makes each factor simply connected, hence semisimple, and
  `DirectProduct.isSemisimple_tensor` gives semisimplicity of the product.
* `c_isSemisimple`: if $k$ has characteristic zero, then for every $n$ and every
  matrix representation $\rho$ of $G$ indexed by `Fin n`, the linear map of
  $\rho(c)$ is semisimple. As $\rho$ is multiplicative on sections, $\rho(c)^4=1$.
  Hence $X^4-1$ annihilates the linear map. It is separable because $4\ne 0$ in $k$
  (`Polynomial.separable_X_pow_sub_C`), hence squarefree.
  `Module.End.isSemisimple_of_squarefree_aeval_eq_zero` concludes.
* `rationalMatrix_u_isNilpotent`: if $k$ is perfect, then for every matrix
  representation $\rho$ of $G$ with finite index type, $\rho(u)-1$ is nilpotent.
  Write $u$ as the image of $x$ under `secondRoot k`. Then $\rho(u)$ is the matrix of
  $x$ in the restriction of $\rho$ along `secondRoot k`
  (`MatrixRepresentation.rationalMatrix_restrict`). The vector group is unipotent
  (`VectorGroup.isUnipotent`), affine, and locally of finite type over $k$. The
  private lemmas `vectorGroup_isAffineHom` and `vectorGroup_locallyOfFiniteType` show
  the last two properties from its coordinate ring $k[X]$. Then the unipotent part of
  `perfectFieldUnipotentRationalPoints` gives nilpotence.
* `gamma_not_isSemisimple`: if $k$ has characteristic zero, $\gamma$ is not
  semisimple in the sense of `SemisimplePoint.IsSemisimple`. Suppose it were. Apply
  `SemisimplePoint.eq_one_of_commute_of_mul` to the unipotent vector group, the map
  `secondRoot k` and the section $x$, with semisimple point $c$
  (`c_isSemisimple`). Its hypotheses are that $c$ commutes with the image $u$ of $x$
  (`commute_c_u`) and that $cu=\gamma$ is semisimple (`c_mul_u`). The affineness and
  finite type hypotheses for $G$ come from `isSemisimple_group` through
  `IsConnectedReductive`. The conclusion $u=1$ contradicts `u_ne_one`.

## Assembly

`jordan` takes a field $k$ of characteristic zero; such a field is perfect, and
nontrivial. The nine components of `JordanStatement` are, in order:
`isSemisimple_group`, `c_mul_u`, `commute_c_u`, `c_pow_four`, `c_not_mem_center`,
`c_isSemisimple`, `u_ne_one`, `rationalMatrix_u_isNilpotent` and
`gamma_not_isSemisimple`.
