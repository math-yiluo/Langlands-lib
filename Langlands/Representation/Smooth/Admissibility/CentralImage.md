# The central group algebra on fixed vectors

Let $k$ be any field, $G$ any group, and $\rho$ a representation on a
$k$-vector space $V$. In `Langlands.ZCompact`, `centralImage ρ Z` is the
subalgebra $A$ of $\operatorname{End}_k(V)$ given by the range of the algebra
map from $k[Z]$ obtained by restricting $\rho$ to the subgroup $Z$.

For $Z$ central, `commute_action` and `image_mul_comm` prove that this algebra
commutes with $G$ and is commutative. Both follow by linearity from commuting
with individual elements of $Z$. Thus `fixed ρ Z hZ J` is the $A$-submodule
of $V$ whose underlying space over $k$ is `fixedVectors ρ J`, for any subgroup
$J$. Neither smoothness nor a topology is needed here.

## Finite field extension

Assume $\rho$ irreducible. By the bijective-or-zero form of Schur's lemma
applied to each intertwiner, `bijective_of_ne_zero` shows that every nonzero
$a\in A$ acts bijectively on $V$. It acts surjectively on $N=V^J$ as well.
Indeed, the unique preimage of a fixed vector is fixed because $a$ commutes
with $J$.

Suppose $N$ is nonzero and finite as an $A$-module. In `isField_of_fg_fixed`
the equality $N=aN$ gives, by the determinant form of Nakayama's lemma, an
$r\in A$ annihilating $N$ with $r-1\in(a)$. Injectivity of every nonzero
operator in $A$ forces $r=0$. Therefore $a$ divides $1$ in $A$, proving that
$A$ is a field.

If $A$ is also of finite type as a $k$-algebra, `finite_image_of_fg_fixed`
applies Zariski's lemma to obtain $[A:k]<\infty$. Finally,
`finite_fixed_of_fg` handles $N=0$ directly and otherwise restricts scalars
from this finite extension to prove finite dimensionality of `fixedVectors ρ J`.
The argument allows $A$ to be larger than $k$.

## Source

G. Henniart and M.-F. Vignéras, *Representations of a reductive p-adic group
in characteristic distinct from p*, arXiv:2010.06462v3,
`henniart-vigneras-2010-06462-v3`, SHA-256
`053dbcb326e41488e7951f789a1c02e4da1247c64d0264888d48c913b007938f`.
See Remark 2.3 on p. 6, §3.1 on p. 7, Proposition 3.6 on p. 8, and the
paragraph before Proposition 3.8 and Remark 3.9(2) on p. 9. The reduction
above derives the field property directly on a nonzero fixed space using the
ambient irreducible representation. It avoids needing simplicity as a Hecke
module and isolates finite type of the central image as a separate input.
