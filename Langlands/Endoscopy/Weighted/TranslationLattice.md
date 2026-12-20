# Counting modulo a translation lattice

In the geometric formula of `Langlands.Endoscopy.Weighted.WeightedCount`,
the double coset $HgK$ receives the multiplicity $[T:H\cap gKg^{-1}]$,
where $H$ is the stabilizer of the Lie algebra element and $T$ its largest
compact subgroup. This module realizes that multiplicity by counting points
of a finer quotient. In particular it gives a way to retain the action of
an automorphism on the individual points contributing to an orbit.

## The fibres

`TranslationLattice T Λ` consists of a homomorphism $\iota\colon\Lambda\to H$
such that $\iota^{-1}T=\{1\}$ and $H=\iota(\Lambda)T$. These are the only
requirements on the group of translations here. Write
$Y=\iota(\Lambda)\backslash G/K$ and $D=H\backslash G/K$. The map
`project` from $G/K$ onto $Y$ identifies precisely the points related by a
translation. If all stabilizers $J_g=H\cap gKg^{-1}$ lie in $T$, the
translation action on $G/K$ is free.

For $d=HgK$ with the chosen representative $g=d.\mathrm{out}$, assume
$J_g\leq T$. The fibre over $d$ of `toOrbit` from $Y$ to $D$ is in
bijection with $T/J_g$ by sending $t$ to the class of $tg$
(`fiberEquiv`). Surjectivity follows from the factorization of $H$.
For injectivity, an equality $tg=\iota(l)sgk$ with $k\in K$ implies
$(\iota(l)s)^{-1}t\in J_g$. Since $s,t\in T$, this puts $\iota(l)$ in
$T$ and gives $l=1$. Conversely $s^{-1}t\in J_g$ already implies equality
in $G/K$.

## Weights

Let $H$ be closed in a topological group $G$, let $K$ be compact open,
and let $T$ be the largest compact subgroup of $H$. Each $J_g$ is compact
and open in $H$, hence contained in $T$ and of finite index there. Given
$w\colon H\backslash G\to\mathbb R$, evaluate it on the chosen representative
of each double coset and pull the result back to $Y$. If $w$ is right
$K$-invariant, `weight_mk` shows the result at the class of $g$ is simply
$w(Hg)$. If the support of $w$ is contained in a compact set, the open
double coset cells cover that set with a finite subcover. Their inverse
images in $Y$ are finite by the fibre calculation, giving `finite_support`.

`tsum_weight` sums the nonnegative part of the pulled back weight, first
along the fibres and then over $D$, in the extended nonnegative reals.
Each inner sum supplies precisely the relative index of $J_g$ in $T$.
For `LieSumData.weightedUnit` the weight is already nonnegative. If its
pullback has finite support, `LieSumData.weightedCount_eq_sum` restricts
the sum to that support, takes real values and embeds into $\mathbb C$.
This identifies the actual geometric `weightedCount` with an ordinary
finite sum once the complement and finiteness are supplied.
