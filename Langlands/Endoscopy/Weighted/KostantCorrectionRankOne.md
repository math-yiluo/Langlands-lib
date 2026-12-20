# The simple representative and Gauss factorization

The rank-one Gauss relation for the pinned maps gives `simple_factor`, the identity
that allows a negative simple root point to pass through a corrected representative.
`normalizes` and `simple_eq` identify the action of the representative on the torus.

Write $A(x)=x_a(x)$, $B(y)=x_{-a}(y)$ and $D(v)=a^\vee(v)$, viewed in the
ambient group. These calculations derive the identities needed for
`KostantCorrectionStatement` from the relation in `KostantRootMaps`. On each
test scheme and whenever $v=1+xy$ is a unit, that relation gives
$$
A(x)B(y)=B(v^{-1}y)D(v)A(v^{-1}x).
$$
Use $x=v$ and $y=1-v^{-1}$. Additivity of $B$ and the weight $-2$ for the
coroot action on $B$ give
$$
B(-v^{-1})A(v)B(-v^{-1})=D(v)n,\qquad n=B(-1)A(1)B(-1).
$$
Conjugating $n$ by a torus point $h$ produces the left hand side with
$v=a(h)$ by equivariance of both root maps. Thus $nhn^{-1}=D(a(h))^{-1}h$,
which realizes the lattice reflection on the torus.

The definition of `simpleLift` uses $A(1)B(-1)A(1)$. To identify this
with $n$, `braid` takes the inverses of the Gauss identities at $(1,1)$
and $(-1,-1)$, combines like root factors using $1/2+1/2=1$, and cancels.
Here `GoodCharacteristic.two_ne_zero` supplies the unit $2$ at a simple
root. Finally, multiplication of the scaled identity by $B(t^{-1})$ on
the left cancels its first factor and gives
$$
B(t^{-1})D(t)\,\mathrm{simpleLift}(a)=A(t)B(-t^{-1}).
$$
