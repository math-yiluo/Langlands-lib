# Finiteness and cyclic vanishing for a dual centre

`Langlands.Stabilization.Coefficient.kerOneFacts` proves
[`KerOneStatement`](KerOne.md). Let $F$ be a number field and let
$\Gamma=\operatorname{Gal}(\bar F/F)$ act by $\rho$ on a finitely generated
abelian group $M$ with open action kernel $H$. Write
$A=\operatorname{Hom}(M,\mathbb C^\times)$ additively, with the discrete
coefficient topology and the contragredient action of
[`centreRep`](Centre.md). The group `kerOne ρ hρ` of locally trivial
classes in $H^1_{\mathrm{cts}}(\Gamma,A)$ is finite. It is trivial when
$\Delta=\Gamma/H$ is cyclic.

## From local triviality to a finite quotient

Represent a class by a locally constant cocycle $a$. The degree-one
differential gives $a(gh)=a(g)+g a(h)$, and
`ProfiniteCohomology.cohomologyπ_one_eq_zero_iff` identifies zero classes
with cocycles $g\mapsto gb-b$. The same criterion applies after restriction
at a finite place $v$. Local vanishing persists if we compose the standard
embedding at $v$ with $t^{-1}$ for $t\in\Gamma$, by
`localCohomologyMap_apply_eq_zero_iff`. The resulting decomposition map
sends the chosen geometric Frobenius lift to $t\operatorname{Fr}_v t^{-1}$.
Thus `frobenius_coboundary` gives a coboundary equation at each such conjugate.

For each $g\in\Gamma$ the coset $gH$ and the fibre of $a$ at $a(g)$ are
open and contain $g$. Their intersection contains a conjugate $s$ as above
by `dense_conjugates_globalGeometricFrobenius_degreeOne` in
[`FrobeniusDensity`](../../Galois/FrobeniusDensity.md). Since $H$ acts
trivially on $M$, it also fixes every element of $A$ by precomposition.
Hence $s$ and $g$ act alike on $A$ and $a(s)=a(g)$. This proves
$$
  \forall g\in\Gamma\quad\exists b_g\in A,\qquad a(g)=g b_g-b_g.
$$
Only the finite-place conditions of the localization kernel enter this argument.

In particular, $a$ vanishes on $H$. The cocycle law then makes $a$ constant
on each coset. The quotient $\Delta$ is finite because $H$ is open in the
compact group $\Gamma$. If $\Delta$ is cyclic, take a lift $s$ of a generator.
Induction gives $a(s^j)=s^j b_s-b_s$ for every natural number $j$. Every
coset contains such a power, so $b_s$ works for all $g$ and the class is zero.

## Bounding the orders of the values

For the general case let $n=|\Delta|$ and let $S$ be the sum of the values
of $a$ over a system of coset representatives. Left translation permutes the
cosets. Summing the cocycle law therefore gives
$$
  n a(g)+gS=S.
$$
Let $T$ be the torsion subgroup of $M$, $d=|T|$ and $k=dn$. The group
$T$ is finite and $M/T$ is free over $\mathbb Z$. The character $dS$
kills $T$, since $(dS)(x)=S(dx)$ in additive notation. Multiplication by
$k$ on $\mathbb C^\times$ is surjective by algebraic closedness. By
projectivity of $M/T$ the character induced by $dS$ lifts along this map.
Pulling back to $M$ gives $b\in A$ with $kb=dS$ (`divide_character`).
This argument permits torsion in $M$ and requires no equivariant splitting.

The adjusted cocycle $a'(g)=a(g)+gb-b$ still factors through $\Delta$ and
satisfies
$$
  k a'(g)=d\bigl(n a(g)+gS-S\bigr)=0.
$$
The group $A[k]$ is finite, since evaluation on finitely many generators
of $M$ injects it into a finite product of groups of $k$-th roots of unity.
For each locally trivial class choose such an adjusted function
$\Delta\to A[k]$. If two choices coincide, the original cocycles differ by
the coboundary of the difference of their adjusting elements
(`class_eq_of_adjusted_eq`). This gives an injection of the localization
kernel into the finite set of these functions and proves finiteness.
