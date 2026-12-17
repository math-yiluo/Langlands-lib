# Proof of the canonical quotient formula

`tameCanonical` proves `TameCanonicalStatement` from the module
`Langlands.Ngo.Local.TameCanonical`. Write $n$ for the degree of
$L/K((t))$. The proof uses three published results:

* `tameQuotient`, which proves `TameQuotientStatement`, for a single choice
  of coordinates and generator;
* `tameTransport`, which proves `TameTransportStatement`, to compare two
  choices;
* `tameNeutralReduction`, which proves `TameNeutralReductionStatement`, for
  the kernel.

The intermediate lemmas are as follows.

**Order.** `tameOrder_independent` says that any two coordinate systems $c,d$
on the given splitting field give the same order. It is the first clause of
`tameOrder_transport`, applied to the identity maps of $K$ and $L$. These
maps are compatible over $K[[t]]$ because `PowerSeries.map` of the identity
is the identity. In particular the parameter of $d$ has order one in $c$.

**Eigenvalue.** In `tame_rotation_eigenvalue`, let $\sigma$ be a generator
for $(c,\zeta)$ and let $\sigma^a$ be a generator for $(d,\eta)$. Then
$\eta=\zeta^a$. Let $u_d$ be the parameter of $d$. The rotation formula
`tame_rotation` for $\sigma$ in $c$ preserves the order and multiplies the
leading coefficient by $\zeta$ to the power of the order. Induction on $j$
therefore shows that $\sigma^j(u_d)$ has order one in $c$ and leading
coefficient $\zeta^j$ times that of $u_d$. For $j=a$,
`tame_parameter_rotation` gives $\sigma^a(u_d)=\eta\,u_d$ with $\eta$ a
constant. By `tame_constant_spec` this constant has leading coefficient
$\eta$ in $c$. Cancelling the leading coefficient of $u_d$ gives
$\eta=\zeta^a$.

**Equivariance.** Assume $\theta(i)=\theta(j)$ implies $\rho(i)=\rho(j)$,
and let $\theta(g)$ be a generator. By the second clause of `IsGenerator`,
every $\theta(j)$ is a power $\theta(g)^a$. Hence $\rho(j)=\rho(g)^a$, and
$\rho(g)^n=1$ because $\theta(g)$ has order $n$. `inertiaTorus_eq`
identifies `inertiaTorus θ ρ`, the intersection over all $j\in I$, with
`tameTorus (ρ g) (θ g)`. One inclusion is the infimum bound. For the other,
equivariance for $(\rho(g),\theta(g))$ gives equivariance for
$(\rho(g)^a,\theta(g)^a)$ by induction on $a$.

**Change of choice.** Let $(c,\zeta,g)$ and $(d,\eta,i)$ be two choices,
with $\zeta$ and $\eta$ primitive $n$th roots of unity, $\theta(g)$ a
generator for $(c,\zeta)$ and $\theta(i)$ a generator for $(d,\eta)$.
`tameRepresents_change` says that `tameRepresents c ζ (ρ g) p y` implies
`tameRepresents d η (ρ i) p y`. Write $\theta(i)=\theta(g)^a$. Then
$\rho(i)=\rho(g)^a$, and the eigenvalue lemma gives $\eta=\zeta^a$. Since
$\zeta^a$ is primitive, `IsPrimitiveRoot.pow_iff_coprime` makes $a$
coprime to $n$. This needs only $n>0$ (`Module.finrank_pos`), so it
covers $n=1$ as well. The third clause
of `tameTransport` applies with the coordinates $c,d$, the identity maps of
$K$ and $L$, $s=\rho(g)$, $s'=\rho(i)$ and $b$ the identity of $X$, using
$s^n=1$ and $\zeta^n=1$. It gives the formula for $(d,\zeta^a,\rho(i))$.
The roles of the two choices are symmetric, so the implication holds in
both directions.

**Cocharacters.** The invariant perfect pairing $e$ forces the cocharacter
action $\tau$ to factor through $\theta$ as well. If $\theta(i)=\theta(j)$,
then for all $y$ and $x$,
$$e(\tau(i)y)(x)=e(y)(\rho(i)^{-1}x)=e(\tau(j)y)(\rho(j)\rho(i)^{-1}x)=e(\tau(j)y)(x).$$
Injectivity of $e$ gives $\tau(i)=\tau(j)$. Hence every $\tau(j)$ is a
power of $\tau(g)$.

**Final theorem.** Fix the given choice $(c,\zeta,g)$. `tameQuotient`,
applied to $c$, $\zeta$, $\theta(g)$, $s=\rho(g)$, the representation
$\tau$, the element $g$ and the pairing $e$, gives a surjective
homomorphism $q$ from `tameTorus (ρ g) (θ g)` onto the coinvariants $Y_I$.
It satisfies the representation criterion for $(c,\zeta,g)$. Composing $q$
with the isomorphism `MulEquiv.subgroupCongr` of `inertiaTorus_eq` gives
the required map $f$, and $f$ is surjective.

Now let $(d,\eta,i)$ be any choice. The change-of-choice lemma, in both
directions, turns the criterion for $(c,\zeta,g)$ into the criterion for
$(d,\eta,i)$. Take $y=0$: then $f(p)=1$ exactly when
`tameRepresents d η (ρ i) p 0` holds. By `tameRepresents_zero_iff` this is
`tameNeutral d (ρ i) p`. The third clause of `tameNeutralReduction` applies
to $d$, the generator $\theta(i)$, the element $i$ and the point $p$ of
`tameTorus (ρ i) (θ i)`, using `inertiaTorus_eq` for $i$. Every $\rho(j)$ is
a power of $\rho(i)$, and the clause turns `tameNeutral` into the
condition on integral lifts with neutral reduction.

For uniqueness, let $f'$ be another such map, and let $p$ be a point. By
`Coinvariants.mk_surjective` choose $y$ with $f(p)$ the class of $y$. The
criterion for $f$ at $(c,\zeta,g)$ gives `tameRepresents c ζ (ρ g) p (e y)`.
The criterion for $f'$ at the same choice then gives $f'(p)$ equal to the
class of $y$, which is $f(p)$.
