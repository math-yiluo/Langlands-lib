# Pinned root subgroups of split Sp and odd SO

`Langlands.Endoscopy.SplitBC.root` proves [RootStatement](SplitBCStatement.md)
over every characteristic-zero field $F$. For each `i : Fin n`, the matrix
$x_i(a)$ preserves the specified Gram matrix, has determinant one and is upper
unitriangular. The map $a\mapsto x_i(a)$ is injective, sends zero to the
identity and takes addition to multiplication. The theorem `rootLaws` supplies
the argument of `rootHom` that bundles these matrices into a homomorphism
with values in `unipotent`. In rank zero the index type is empty.

## The quadratic term and the addition law

Write $r$ and $c$ for `row b i` and `nextCol b i`, and $\bar j$ for
`Fin.rev j`. In the [matrix model](SplitBC.md), $X=\texttt{rootVector}$ is
$E_{rc}-E_{\bar c,\bar r}$ except at the last symplectic root, where
$\bar r=c$ and $X=E_{rc}$. The inequalities $r<c$, $\bar c<\bar r$ and
$r<\bar r$ eliminate all products in $X^2$ apart from the possible term
$-E_{rc}E_{\bar c,\bar r}$. This term survives exactly when $c=\bar c$,
at the last odd orthogonal root. There $X^2=-E_{r,\bar r}$. In all cases
$X^3=0$. These are `rootVector_sq` and `rootVector_cube`.

Consequently `rootMatrix_expansion` gives the same polynomial in both families,

$$x_i(a)=I+aX+\frac{a^2}{2}X^2.$$

It gives $x_i(0)=I$ immediately. In `rootMatrix_add`, distributing the product
$x_i(a)x_i(d)$ and discarding terms of degree at least three in $X$ leaves
coefficients $a+d$ and $a^2/2+ad+d^2/2=(a+d)^2/2$. In particular the mixed
term at $(r,\bar r)$ for the short root is $-ad$.

## Preservation of the form

Let $Q=\texttt{gram}$ and $s_j=Q_{j,\bar j}$. Multiplication by a matrix unit gives

$$E_{rc}^{t}Q=s_r E_{c,\bar r},\qquad QE_{rc}=s_{\bar r}E_{\bar r,c}.$$

When the reflected term is present, $s_r=s_c$ and
$s_{\bar r}=s_{\bar c}$. Subtracting the corresponding formulas for
$E_{\bar c,\bar r}$ gives $X^t Q=-QX$. For the last symplectic root the
two units on the right coincide and $s_r=-s_{\bar r}$, giving the same
identity. This proves `rootVector_skew`. Applying it twice gives
$(X^2)^t Q=QX^2$. Thus `rootMatrix_transpose_gram` moves $Q$ past the
transpose by changing $a$ to $-a$. Multiplication on the right by $x_i(a)$
and the addition law give $x_i(a)^tQx_i(a)=Q$.

## Membership and injectivity

Every correction to $I$ lies strictly above the diagonal by the same three
index inequalities. `rootMatrix_unitriangular` proves the entry conditions
of `GeneralLinear.upperUnipotent`, and `Matrix.det_of_isUpperTriangular`
gives determinant one as the product of the diagonal entries. For any GL
matrix realizing $x_i(a)$, the isometry equation gives membership in
`UnitaryGroup.ofForm` with the identity on coefficients. The determinant
calculation supplies the extra condition in `points` for odd SO.

Both possible corrections to $I+aE_{rc}$ have column $\bar r$. When
$\bar r=c$, both corrections are absent. Hence `rootMatrix_own_entry`
reads $a$ at $(r,c)$ for every root. Applying this entry map to a matrix
equality proves `rootMatrix_injective`.

The forms and root vectors follow Atobe, Gan, Ichino, Kaletha, Mínguez and
Shin, Appendix A.3, pp. 140–141, `agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
The argument above derives the matrix identities algebraically from those
coordinates and uses no topology on $F$.
