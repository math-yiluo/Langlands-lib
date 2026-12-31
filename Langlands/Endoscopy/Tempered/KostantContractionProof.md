# Locating a Kostant value by rational contraction

`Langlands.Endoscopy.Tempered.kostantContraction` proves
[KostantContractionStatement](KostantContractionStatement.md).

Choose an $F$-linear left inverse $P$ to $J$. Write $A(t)$ for the adjoint
action of the principal cocharacter at the image of $t$ in $K^\times$.
By `Ngo.KostantSquare.grade` the action on degree $d$ is multiplication by
$(t^2)^d$. This scalar lies in the image of $F$, so after restricting scalars
we may apply $P$ to a homogeneous vector before multiplying by it.
This lets us compute limits in $V$ without a topology on $K$ or a
continuity assumption on $P$.

Membership in the slice implies that $Jy-Jx$ lies in the centralizer of the
pinned raising vector. Here the scalar extension in the definition of the
slice is the identity. By `Ngo.principalBorelDecomposition` the centralizer
is the sum of its homogeneous pieces of degrees $d\ge 0$. Set $u_n=(s^2)^n$.
For a vector $z$ in one such piece,

$$u_n P(A(s^n) z) = u_n^{d+1} P(z) \longrightarrow 0.$$

The property holds at zero and is closed under addition by linearity of
$P$ and $A(s^n)$ and continuity of addition in $V$. Thus
`Submodule.iSup_induction` gives the same limit for $z=Jy-Jx$.
The lowering vector $Jx$ has degree $-1$, so the same expression on $Jx$
is constantly $x$. Adding the limits and using equivariance and $PJ=1$
gives the claimed convergence in $V$.

By exhaustion choose $i$ and $g$ with $y=g^{-1} X_i$. Each term of the
convergent sequence uses the group element $g\alpha(s^n)^{-1}$ in the
incidence test. Thus $x$ lies in the required closure for $i$, forcing
$i=i_0$. The element $g^{-1}$ gives the desired translate.
