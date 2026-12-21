# The integral product model

J. Arthur, *A stable trace formula II. Global descent formulas*, §1,
pp. 11–13, uses a choice of hyperspecial subgroups outside a finite set
of places and conjugates the semisimple element into those subgroups.
For the point of [Jordan](Jordan.md), the identity conjugator suffices
for the split product model. The construction below supplies the
algebraic model and its points.

Write $G_B=\mathrm{SL}_{2,B}\times\mathrm{SL}_{2,B}$ over any commutative
ring $B$. The two factors are reductive, hence so is $G_B$. For a
ring map $R\to A$, the group scheme isomorphism `changeIso` identifies
the pullback of $G_R$ with $G_A$. On any test scheme $T$ over $A$ the
two functors of points give pairs of determinant-one matrices over
$\Gamma(T,\mathcal O_T)$. The two matrix identifications are natural
in $T$, so they determine the isomorphism by representability.

`changeSection` pulls a section back and then applies this isomorphism.
The first projection of the pullback section is the original section
precomposed with $\operatorname{Spec} A\to\operatorname{Spec} R$.
Using naturality of global sections of an affine scheme gives
`coordinates_changeSection`, which applies the ring map entrywise to
both matrices. It preserves the quarter turn by its four entries and
the transvection by functoriality of transvections.
Consequently `c`, `u`, and `gamma` all commute with change of base.

Let $F\to L$ be a field extension and $R$ an integral domain with
fraction field $L$. The integral model `integralModel F L R` has group
$G_R$. Its generic isomorphism is the composite
\[
 (G_R)_L \longrightarrow G_L \longrightarrow (G_F)_L
\]
of the first comparison with the inverse of the second. In particular
the construction requires no inclusion $F\subset R$. If an $R$-section
and an $F$-section give the same element of $G_L(L)$, cancellation of
the second isomorphism with its inverse proves `integralPointMap_eq`.
This identifies the integral image of the former with the scalar
extension of the latter.

`level` is the image of the integral points in $G_F(L)$ in the
coefficient convention. The three specializations `c_mem_level`,
`u_mem_level`, and `gamma_mem_level` use the corresponding sections
over $R$ as witnesses. In particular these inclusions apply with
$L=F_v$ and $R=\mathcal O_v$ at every finite place, including places
over $2$. The separate unit test for the Weyl discriminant is discussed
in [Discriminant](Discriminant.md).
