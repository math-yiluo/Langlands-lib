# Normalized twisted trace of a full Levi intersection

`TraceImage.Graded.Cells.fullOrbit` proves `FullOrbit` from `GradedMackeyCells`.
Let $x$ represent the orbit and write $f$ and $a$ for the Levi isomorphism and
change of origin in `Transport`. For an admissible inducing representation $\pi$
with intertwiner $A$, every trace satisfying `OrbitTrace` is the twisted
distribution of

$$
  \bigl(\pi\circ f,\ \omega(x)\,\pi(a) A\bigr)
$$

with the given Haar measure on the source Levi. The proof is an internal
calculation with compact induction, quotient measures and the rational
parabolic data. It takes the orbit model and its descent laws as hypotheses.

## Integration on the radical quotient

Write $P_C=L_C U_C$ and $P_D=L_D U_D$ for the two parabolics in the ambient
rational points. Put $H=P_C\cap x^{-1}P_Dx$. The section space is compact
induction from $H$ to $P_C$ with the normalized inducing coefficient pulled
back along conjugation by $x$. The kernel $K$ of the Levi projection on $P_C$
identifies with $U_C$. Put $I=U_C\cap x^{-1}U_Dx$, viewed inside $K$.

The Levi factors are carried to one another by $x$. In `embeddings`, density
of rational points of the reductive Levi upgrades this equality to one of
scheme morphisms. Choose defining cocharacters of the two parabolics after
moving the second by $x^{-1}$. Their centralizers coincide. The dynamic
unipotent intersection lemma then gives $K\cap H=I$ in `intersection`.
Also $L_C\subset H$. On $I$ the conjugated argument of the coefficient lies
in $U_D$, so the Levi projection is trivial and the half modulus is one
(`trivial_fiber`).

The general split projection calculation `comparison` integrates the values
of a section on $I\backslash K$. Every element of $K$ belongs to a compact
open subgroup by the compact subgroup property of the rational unipotent
radical. This supplies unimodularity for both groups. Choose a compatible
quotient measure. Right invariance makes the integral factor through
coinvariants. The kernel and surjectivity theorems for `splitKernelValueIntegral`
apply with the identity on the coefficient space, since $I$ acts trivially.
They give a linear equivalence $e$ from the actual coinvariants to the space of
$\pi$. In `compute` the equality of the radical subgroup of $P_C$ with the
projection kernel transports the calculation to the subgroup in `OrbitTrace`.

## The two normalization factors

Let $J(v)=e([v])$ and denote the forward Haar character of an automorphism
$\varphi$ by $d(\varphi)$. Suppose $\varphi$ preserves $I$ and the sections
satisfy $w(\varphi n)=B(v(n))$ on $K$. The quotient automorphism pushes the
measure forward by $d(\varphi|_I)/d(\varphi)$. Applying the algebraic integral
to the equality of simple functions gives

$$
  d(\varphi|_I) J(w)=d(\varphi) B(J(v)).
$$

In `balance`, the parabolic squared modulus theorem applied to the common
Levi gives the product of the two radical moduli as the square of the modulus
on $I$. The second radical and its Levi argument are transported by conjugation.
The lemma `scales` extends this identity to compatible radical automorphisms
when some positive power of their ambient action is inner by an element of
$L_C$. It iterates the automorphisms, computes each iterated Haar character by
the corresponding closed subgroup normalizer character, and cancels the common
positive power. Thus for radical scales $r^2$ and $s^2$ with nonnegative roots,
the intersection scale is $rs$. The integrated formula for
$w(\varphi n)=s B(v(n))$ reduces to $J(w)=r B(J(v))$.

For the twisted action, `inner_origin` proves the required power condition.
The rational inner powers from `TwistedIwasawa.twistedIwasawa` on the ambient
group and on the Levi give a common multiple. The extra conjugation by the
origin is absorbed into the ambient implementer by induction. The restriction
of this power to the Levi is implemented by a Levi element. The discrepancy
centralizes all Levi rational points. By density it fixes the Levi morphism,
so it fixes the defining cocharacter, whose image lies in that Levi. It therefore
belongs to the cocharacter centralizer $L_C$.

## Ordinary translation and the origin

Write $r_C(m)$ and $r_D(m')$ for the positive chart roots. For ordinary
translation by the Levi image of $m$, the radical action is the inverse
origin action followed by the chart action at $m$. Its root is
$r_C(m)/r_C(1)$, and the second root is $r_D(f(m))/r_D(1)$. Conjugating the
radical variable turns right translation into left covariance by the Levi
element in $H$. The coefficient contributes precisely the second root times
$\pi(f(m))$. Hence `integrates_ordinary` gives the first root times
$\pi(f(m))J(v)$.

At the origin the two radical actions are the chart actions at $1$ and $a$.
The equality $x z_C=i_D(a)z_D\alpha(x)$ makes them compatible. In `origin_value`
the law `AtOrigin` applies with inducing radical coordinate $1$. The character
is trivial on $U_C$, leaving $\omega(x)$. Thus `integrates_origin` gives

$$
 J(Tv)=r_C(1)\,\omega(x)\,\pi(a)A(J(v)).
$$

The ordinary and twisted descent laws in `OrbitTrace` cancel the remaining
source roots. Surjectivity of the coinvariant map now gives both intertwining
identities on the entire quotient. The lemma `trace_eq` applies
`BaseChange.twistedDistribution_eq_of_equivalent` to conclude. The ambient
character admissibility and the separate intertwining assumptions need no
additional use once the orbit laws have been supplied.
