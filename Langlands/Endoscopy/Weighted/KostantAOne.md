# A quadratic orbit and its rational Kostant value in SL₂

Let $F$ be a nonarchimedean local field, $2\ne 0$ in $F$, and put
$K=F^{\mathrm{sep}}$. Write $d$ for `LocalField.uniformizer F`. The group
and Levi are both the split $\mathrm{SL}_2$. The datum `Nonstandard.AOne.based`
has weight lattice $\mathbf Z$ and roots $\pm 2$, as for the diagonal
torus $t\mapsto\operatorname{diag}(t,t^{-1})$. `Parameter F` uses the
[regular parameter](RegularParameter.md) for all roots and the trivial
pinned action through the trivial unramified quotient.

`QuadraticDescentStatement` asserts existence of a parameter $b$ and a
rational Lie element $y$ satisfying the following two conditions.

* `QuadraticOrbit` requires integrality and describes **all** representatives.
  A toral vector $X$ represents $b$ exactly when $x=X(1)$ satisfies
  $x^2=d$ in $K$. There is a single $\sigma\in\operatorname{Gal}(K/F)$
  acting by negation and moving every such $X$. Thus the orbit is fixed
  although the split Cartan has no rational lift.
* `Realizes` requires $y$ in `RationalLie.Space` of the actual special linear
  group scheme with matrix $Y_d=\left(\begin{smallmatrix}0&d\\1&0\end{smallmatrix}\right)$.
  For every representative, the matrix of `GeometricLie.extend` of $y$
  is the unique trace-zero matrix $Z$ with $[E_{12},Z-E_{21}]=0$ and
  $\det Z=\det H_x$, where $H_x=\operatorname{diag}(x,-x)$. The statement
  gives a tangent with matrix $H_x$ and a group point over $K$ with matrix
  $$
    C_x=\begin{pmatrix}1&-x\\0&1\end{pmatrix}
        \begin{pmatrix}1&0\\(2x)^{-1}&1\end{pmatrix}
  $$
  whose adjoint action takes that tangent to the extended $y$. Whenever
  $\sigma x=-x$, the matrices satisfy
  $$
    \sigma(C_x)= C_x\operatorname{diag}(2x,(2x)^{-1})
      \begin{pmatrix}0&1\\-1&0\end{pmatrix}.
  $$
  This is the root value and the order of factors in the rank-one
  [normalizer correction](KostantCorrection.md).

The example is a direct calculation motivated by Halleck-Dubé,
*The weighted fundamental lemma for non-split groups*, §16.1, where the
local basepoint comes from the Kostant section at a generically regular
integral parameter. In Ngô, *Le lemme fondamental pour les algèbres de Lie*,
§1.2, Lemma 1.2.1 and (1.2.2), the slice translates the centralizer of
the raising element by the lowering element. Here these are $E_{12}$ and
$E_{21}$, and determinant specifies the characteristic polynomial at
trace zero. The test uses this explicit matrix description of the slice
and the invariant. It does not identify a general pinned Chevalley map
with determinant. The bound $2\ne 0$ suffices for this calculation alone,
including mixed characteristic. The general bound of characteristic zero
or $p>2h$ and the residue characteristic bounds in field comparisons are
separate. This file states the example.
