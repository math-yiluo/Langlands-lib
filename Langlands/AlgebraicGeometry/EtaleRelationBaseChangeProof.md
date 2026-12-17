# Base change for étale quotients by open relations

`Langlands.AlgebraicGeometry.etaleRelationBaseChange` proves
`EtaleRelationBaseChangeStatement` for every morphism of schemes
$f:Y\to X$. The argument uses the definitions of `EtaleRelationQuotient`
and the description of `directImage` in `Langlands.Geometry.EtaleDirectImage`.
It constructs the universal arrow directly, without a stalk comparison.

## Maps out of the quotient

For a sheaf $H$ of abelian groups, `Reps M H` consists of families of
homomorphisms $t_U:M\to H(U)$ compatible with étale restriction. For a
map $q:\underline M_X\to F$, the family `reps q` has components
`sections q U`. Write $N(U)$ for `common N U`, the intersection of the
subgroups at the images of the points of $U$. The property `Universal N q`
says that `reps q` kills $N(U)$ at each $U$ and that every such family
with values in any $H$ factors uniquely through `reps q` by a sheaf
morphism $F\to H$.

`universal_of_surjective` proves this property for the sheafification of
a pointwise surjection $p$ from the constant presheaf to a presheaf $P$
with $\ker(p_U)=N(U)$ for nonempty $U$. Naturality of the sheafification
unit identifies the family of representatives with $p$ followed by the
unit on $P$. The kernel condition ensures that a family killing the
relations factors through $p_U$ by `AddMonoidHom.liftOfSurjective`.
For empty $U$ the empty family covers $U$, so every homomorphism to
$H(U)$ is zero and the factorization still exists. Cancelling the
surjections proves naturality of the factors. `sheafifyLift` extends the
resulting map from $P$ to its sheafification. Uniqueness follows from
`sheafify_hom_ext` and cancellation of $p$.

For `projection N` take the quotients $M/N(U)$. When all $N_x=A$, take
instead the constant presheaf with value $M/A$, giving `constantProjection`.
The nonempty restriction in the kernel condition matters here because
$N(\varnothing)=M$ even if $A$ is proper.

## Comparing the relations

For a sheaf $H$ on $Y$, `pushReps` sends $t$ to the family on $X$ with
values in $f_*H$ given by $U\mapsto t_{U\times_X Y}$. This is bijective
by `push_bijective`. A family is determined by its value at the terminal
object, and `etaleObjectPullback` preserves terminal objects. Restricting
the given value there to all étale objects over $Y$ supplies the inverse.

`kills_push_iff` shows that this bijection respects the conditions on
relations in both directions. Each relation on $U$ holds on $U\times_X Y$
by the pullback square. Conversely, let $m$ be a relation on an étale
$V\to Y$ for $N\circ f$. The open locus $W=\{x\mid m\in N_x\}$ is an
étale object over $X$, and the composite $V\to X$ factors through $W$.
Thus `open_test` supplies a map $V\to W\times_X Y$. Vanishing of
$t_{W\times_X Y}(m)$ implies vanishing of $t_V(m)$ by restriction.

## The universal arrow

Suppose $q$ and $r$ satisfy the respective universal properties for $N$
and $N\circ f$, with targets $F$ and $T$. In `inverse_of_universal`, the
family `pushReps f (reps r)` factors through `reps q` by a morphism
$\eta:F\to f_*T$. The component equations give the required compatibility
on constant representatives. Given $a:F\to f_*H$, the family obtained by
applying $a$ to `reps q` corresponds to a unique family on $Y$ killing
the pulled-back relations. It factors through `reps r` by a unique
$b:T\to H$. Then $f_*b\circ\eta=a$ by uniqueness on $X$, and every
solution induces that same family on $Y$ by injectivity of `pushReps`.
This proves `IsInverseImage`. Using the two choices of quotient on $Y$
gives both conclusions.
