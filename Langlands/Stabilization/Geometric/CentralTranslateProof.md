# Isolating a central translate and recovering its coefficients

`Langlands.Stabilization.Geometric.centralTranslate` proves
[`CentralTranslateStatement`](CentralTranslate.md). Write $B_z$ for the
support of the coefficient vector $c_z$. The isolation argument only uses
$D_{z,j}$ with $j\in B_z$. Independence enters after isolation.

## Separating two translates

Work in the commutative algebra $R$ given by the center of $A$, with its
natural action $\rho$ on $E$. For $z\ne y$, let $t\in R$ be the central
operator supplied by the hypothesis, with scalars $a\ne b$ and powers
$m,n$. Identify scalars with their images in $R$. The difference
$(t-b)-(t-a)=a-b$ is a unit. Multiplication by its inverse gives a
Bézout identity for $t-a$ and $t-b$. In `splitShiftPowers`,
`IsCoprime.pow` gives the corresponding identity for their powers,
including when an exponent is zero. By commutativity we may write it as
$$
 (t-a)^m u + P = 1, \qquad P=(t-b)^n v.
$$
Mapping to endomorphisms puts each shift power on the left, so that it
acts last on a test. For $j\in B_z$, applying $D_{z,j}$ to the first
identity evaluated at $g$ kills the term with $(\rho(t)-aI)^m$ and gives
$D_{z,j}(\rho(P)g)=D_{z,j}(g)$. For $j\in B_y$, the second identity gives
$D_{y,j}(\rho(P)g)=0$.

## From a finite set to the whole orbit

Fix $z$. For every finite set $s$ of translates excluding $z$, the local
lemma `separate` constructs a single $Q\in R$ that preserves the specified
values at $z$ and kills them at each member of $s$ **on every test**.
Start with the identity for the empty set. To add $y$, take $P$ as above
and use $QP$. The old vanishing holds by applying $Q$ to $\rho(P)g$.
The new vanishing follows by writing $QP=PQ$ and applying $P$ to
$\rho(Q)g$. Both factors preserve the target values.

For a fixed $f$, use the finite set
$$
 s=\{y\ne z\mid \exists T\in A,\ \exists j\in B_y,\ D_{y,j}(Tf)\ne 0\}.
$$
If any $y\ne z$ still contributed at $\rho(Q)f$, the element $Q$ of $A$
would itself witness $y\in s$, contradicting the vanishing just proved.
This is where the finite bound over the entire orbit $Af$ is used.

## Recovering the coefficients

Let $L_y=\sum_{j\in B_y}c_y(j)D_{y,j}$, expressed in Lean by
`Finsupp.linearCombination`. Evaluate the assumed vanishing sum on the
isolated test. Every summand away from $z$ is zero term by term, so
`finsum_eq_single` gives
$$
 0=\sum_y^{\mathrm{fin}} L_y(\rho(Q)f)=L_z(\rho(Q)f)=L_z(f).
$$
This holds for every $f$, even though $Q$ may depend on $f$. Hence
$L_z=0$. Linear independence at $z$ says precisely that the linear
combination map is injective, so $c_z=0$. Varying $z$ gives $c=0$.

This algebraic criterion addresses the coefficient argument in James
Arthur, *A stable trace formula III. Proof of the main theorems*
(`arthur-stable-trace-formula-III`, §9, pp. 129–131, (9.3) and (9.4)).
Its application to admissible tests or admissible unstable tests requires
verifying the orbit bound, the separating operator hypotheses and the
independence of the forms at each translate on the chosen space.
