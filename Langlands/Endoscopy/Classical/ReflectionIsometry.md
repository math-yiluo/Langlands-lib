# The dual isometry calculation

`Langlands.Endoscopy.ClassicalReflection.Form` takes an invertible residual
matrix $H$ with $H^t=\epsilon H$ and $\epsilon^2=1$. The dual form in the
three-block coordinates of [ReflectionQuotient](ReflectionQuotient.md) is

$$Q=\begin{pmatrix}0&0&1\\0&H&0\\\epsilon 1&0&0\end{pmatrix}.$$

We use dual bases on the outer spaces, absorbing the antidiagonal in one
basis. The exchange with upper-right block $s$ has lower-left block
$\epsilon s^{-t}$. `exchange_form` checks the isometry equation and
`exchange_lie` proves that conjugation preserves the Lie algebra in both
directions. The isometry is allowed to be in the full orthogonal group.
Thus this computation also applies to automorphisms by outer conjugation.

## The two spaces

`lie` uses $X^t Q=-QX$, the linearization of the isometry equation. In
characteristic zero this is the orthogonal Lie algebra also for the special
orthogonal subgroup. For the lower representative with entries $A,C,B$ in
positions $21,32,31$, `mem_coordinates` reduces the equation at zero middle
component to

$$ C=-A^t H,\qquad B^t=-\epsilon B. $$

`independent` gives the inverse linear coordinate maps. Over $\mathbb C$
the tensor square is represented by matrices, with the flip given by
transpose and $g\otimes g$ given by $Z\mapsto gZg^t$. `square I δ` is
the $\delta$-eigenspace of that flip. In particular the two possibilities
are the usual symmetric and alternating tensor realizations of the symmetric
and exterior squares. The latter is zero also for a singleton basis. The
residual dimension is allowed to be zero, so the rectangular space can vanish.

| Original group | Dual form sign $\epsilon$ | Pure space |
|---|---|---|
| Odd special orthogonal | $-1$ | $\operatorname{Sym}^2$ |
| Symplectic | $1$ | $\bigwedge^2$ |
| Even orthogonal of either discriminant | $1$ | $\bigwedge^2$ |

`trDual` and `squareDual` identify the linear duals by the trace of the
product. For the second pairing, test against $X+\delta X^t$ to obtain
twice the unrestricted trace. The full trace tests separate matrices, and
finite dimension gives surjectivity. `gradesEquiv` sends $(P,Z)$ to the
functional $\operatorname{tr}(PA)+\operatorname{tr}(ZB)$ on the actual
quotient. In particular the independent rectangular coordinate on the dual
is a map from the residual standard space to the GL space.

## The action

`inverseLevi g m g` conjugates by $\operatorname{diag}(g^{-1},m^{-1},g^t)$.
Here $m^t Hm=H$, with no determinant restriction. For a refinement, the
middle radical `R` is required to be stable under $D\mapsto m^{-1}Dm$.
This holds automatically for `R` zero. `inverseLevi_lower`, `transform_mem`
and `preserves` check descent. Its transpose `intertwine` on the dual
quotient acts by

$$ (P,Z)\longmapsto (gPm^{-1},gZg^t). $$

The proof uses cyclic invariance of trace on the zero-middle section. The
formula gives a linear representation `gradeMap`, with the product and
identity verified on both coordinates. The first factor is standard tensored
with dual standard. Use the full standard $m$ including the discriminant
isometry in even orthogonal type. For a nontrivial discriminant the Galois
generator interchanges the last two isotropic basis vectors of the residual
space, an isometry of determinant $-1$. It thus acts by inverse composition
on $P$ and trivially on $Z$. With trivial discriminant there is no extra
isometry. This file computes the action for any such input matrix and does
not construct a Weil parameter. `weight` scales $g$ by a scalar and proves
the powers one and two. No analytic identities enter the calculation.

## Source

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations
and co-tempered A-packets of classical groups*, arXiv:2410.13504v3,
`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
See §1.5 pp. 19–20 for dual dimensions, signs and determinants, §1.7 p. 25
for the dual of the adjoint quotient, §2.2 pp. 39–40 for the two factors,
A.3 pp. 140–141 for the forms and the diagram involution, and A.5 pp. 147–148
for the reflection. The trace tests derive the representation formulas from
the matrix equation.
