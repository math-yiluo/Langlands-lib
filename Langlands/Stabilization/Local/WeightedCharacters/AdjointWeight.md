# The endoscopic decomposition of an adjoint weight space

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
X.4.1, pp. 1175–1177, introduce the space $\widehat{\mathfrak g}[\alpha]$
in the discussion of factorization of $L$-functions. The algebraic step of
the proposition on p. 1177 is equation (1), followed by a change of index
from eigenvalues to translates of the endoscopic element. This is the
content of `AdjointWeightDecompositionStatement`.

## Matrix realization

Use one complex matrix representation for the dual Levi `R.dual` and the
ambient dual group `G`, with the former contained in the latter. The matrix
`R.twist` normalizes `G`. Take an endoscopic datum `E` for `R` and write
$s=E.s$ for its twisted semisimple element. The group `twistFixed R` is
$Z=Z(\widehat M)^{\Gamma_F,\widehat\theta}$ in these coordinates.

`matrixLie G` consists of the velocities at zero of curves in `G` through
the identity, using the complex derivative in the matrix space. Only the
derivative at zero is required. Constant curves, products and scalar changes
of parameter give the submodule operations. For a complex matrix Lie group
this describes the usual tangent space, since the derivative lies in the
tangent space and every tangent vector occurs along an exponential curve.
`matrixAd` acts on matrices by $X\mapsto gXg^{-1}$.

Use the character $\alpha$ on all of $Z$ as in the last paragraph of
p. 1175. Surjectivity onto $\mathbb C^\times$ expresses the property used
in choosing $t_x$ on p. 1177. A nontrivial algebraic character on the
connected complex torus already takes every such value, as seen by varying
a coordinate with nonzero exponent. The statement takes the extension and
surjectivity as inputs. The condition of triviality on the fixed ambient
centre lets the source absorb that centre into the kernel when forming the
index set. The linear algebra below only uses the quotient by the kernel.

## The direct sum

`adjointWeight` is the subspace $V$ of `matrixLie G` where each $z\in Z$
acts by $\alpha(z)$. For $q=[z]\in Z/\ker\alpha$, `adjointPiece` is

$$
 P_q=V\cap\ker(\operatorname{Ad}(s)-\alpha(z)^{-1}I).
$$

The statement identifies this space with
$V\cap\ker(\operatorname{Ad}(sz)-I)$, the part of $V$ commuting with
$sz$. This uses the linearized centralizer description of the endoscopic
Lie algebra on p. 1177. The sum of the $P_q$ is internal and equals $V$,
with only finitely many nonzero summands. In Lean the three assertions are
`iSupIndep`, equality of the supremum with `V`, and finiteness of the
subtype of indices having nonzero summand.

A matrix coordinate of a Levi L-group element normalizing `G` preserves
$V$. For an element of `E.group` it also preserves each $P_q$ when its
cocycle value centralizes `G`. This spells out the equivariance needed to
use the decomposition for parameters on pp. 1176–1177. The statement
concerns subspaces and these actions only. It does not assert analytic
continuation or an identity of Euler products.
