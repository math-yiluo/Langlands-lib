# Dilation on the toral quotient and the weight of the discriminant

`Langlands.Ngo.toralDilation` proves `ToralDilationStatement`. It gives
existence and uniqueness of a pair of actions of $\mathbb G_m$ over
$\operatorname{Spec} R$ for every commutative ring $R$ and root datum $P$
with finite root index set $I$. The action on the toral space is scalar
multiplication on affine points. The covering map is equivariant on all
scheme tests, and every affine quotient point $c$ satisfies

$$
  D(a\cdot c)=a^{|I|}D(c)
$$

for each unit $a$ of its test algebra.

The compatibility is the one in Ngô, *Le lemme fondamental pour les algèbres
de Lie*, Publ. Math. IHÉS 111 (2010), §1.1, p. 9. The discriminant in
§1.10, p. 20, uses the differentials of **all** roots. The proof over a
commutative ring derives the weight from this product and constructs the
quotient action directly on invariants.

## Restriction of the Laurent coaction

Write $B=\operatorname{Sym}_R(R\otimes_{\mathbb Z} X)$ and let
$i:E=B^W\hookrightarrow B$ be the inclusion of Weyl invariants.
`spaceUnits` uses `dilateToralPoint` on algebra points of $B$. The action
laws and naturality follow by testing on the linear forms of characters.
Evaluating this action at the universal unit $T$ and the constant inclusion
of $B$ gives a coaction $\rho_B:B\to B[T^{\pm1}]$.

For each Weyl transformation $w$, `dilateToralPoint_action` implies that
applying $w$ to every coefficient of $\rho_B(p)$ gives $\rho_B(wp)$.
Thus `invariant_coeff` places each coefficient of $\rho_B(i(d))$ in the
image of $i$. In `restrictAction`, summing the corresponding Laurent
monomials over the finite support puts this polynomial in the image of
$i_T:E[T^{\pm1}]\to B[T^{\pm1}]$. The latter map is injective by
coefficient comparison. Inverting it on its range gives the algebra map
$\rho_E$ with $i_T\rho_E=\rho_B i$.

Evaluation at $1$ recovers the identity after composing with $i$, hence on
$E$. If $d_n$ is the coefficient of $T^n$ in $\rho_E(d)$, then
$\rho_E(d_n)=d_n T^n$. Indeed, after applying $i_T$ this follows from
`coaction_coefficient_homogeneous` for the original action. In
`actionOfCoaction`, this coefficient identity shows that applying the
coaction to the coefficients gives the same result as substituting the
product of two variables. Evaluating at two units gives the multiplication
law. Evaluation commutes with changes of test algebra, so the result is a
natural action on algebra points of $E$.

## Weight, scheme actions and uniqueness

`dilateToralPoint_discriminant` applied to the universal unit gives
$\rho_B(i(D))=T^{|I|} i(D)$. Injectivity of $i_T$ gives the same identity in
$E[T^{\pm1}]$. `descend_weight` then evaluates coefficients at $c$ and the
variable at $a$. This works even if $c$ has no lift to a toral point over
its test algebra.

`realize` uses full faithfulness of relative spectrum and the affine point
equivalence for $\mathbb G_m$. It glues the natural operations on affine
points into action morphisms by `AffinePoints.exists_over_hom`. Testing
on affine schemes verifies the laws required by `schemeActionOfPointLaws`
and extends equivariance to every test scheme.

The prescribed affine formula determines the action on the toral space.
Equivariance then forces agreement of the quotient actions on points with
a toral lift. In `action_ext_along` the universal pair over $E[T^{\pm1}]$
consists of $T$ and the constant inclusion of $E$. After applying $i_T$ the
quotient point lifts by the constant inclusion of $B$. The two values
therefore agree after this change of algebra, and injectivity of $i_T$
gives equality on the universal pair. Evaluation gives agreement on every
affine test, which determines the action morphism.
