# Twisted p-adic weighted characters on finite blocks

Waldspurger, *La formule des traces locale tordue*, arXiv:1205.1100v2,
§2.7, p. 39 defines the weighted character by the trace of the weight
times the integrated twisted induced action. There are two parameters.
The chamber sum is evaluated at zero in an auxiliary variable. The
result is then continued in the inducing parameter to points outside
general position. `WeightedCharacterStatement` separates these operations
and gives a sufficient set of finite-dimensional hypotheses for the
trace and the imaginary twist calculation of §6.4, pp. 133–134.

## Auxiliary limit and continuation

Let $\Lambda$ be a full height lattice. The inducing parameter $\mu$ lies
in `RealTorus Λ`. The auxiliary variable $\lambda$ lies in the real dual
of a Levi space $\mathfrak a$ in a finite-dimensional real inner product
space with root set $R$. The dual gives imaginary shifts, with the factor
$i$ understood. In the application one takes the root system, Levi space,
height lattice and standard intertwiners for the same induction problem.

Each `WeightBlock` has a finite-dimensional complex inner product space
$H$ embedded by $j$ into the common space $V$ of the induced actions.
For each chamber $Q$, `J` gives the forward intertwiner $J_Q(\mu,\lambda)$
from $H$ to $K_Q$, and `opp` gives the opposite operator. Write
$D_Q(\lambda)=J'_Q(\mu,\lambda)J_Q(\mu,\lambda)$ with $\mu$ fixed.
This is the inverse of Waldspurger's $\mu_{Q|P}$ factor. The chamber
operator `WeightedReal.RegularWeight.chamber` is
$$
 D_Q(0)D_Q(\lambda/2)^{-1}
 J_Q(\mu,0)^{-1}J_Q(\mu,\lambda).
$$
The half-shift occurs only in the inverse product factor.
`BanachWeight.weightedSum` uses the chamber denominators of the given
root set and Levi space. The limit is taken as $\lambda\to0$ in their
common nonvanishing locus.

For finite coefficient systems $N_X$ of endomorphisms and $d_X$ of
scalars the block defines
$$
 W_H(\mu)=\left(\sum_X e_X(\mu)d_X\right)^{-1}
               \sum_X e_X(\mu)N_X,\qquad e_X(\mu)=\texttt{phase}\ X\ \mu.
$$
`Regular R S` requires the denominator to be nonzero on the whole
imaginary torus. On the dense set $S$ it requires `RegularData` and
equality of this fraction with `RegularWeight.weight`, defined by the
limit operator `limUnder`. In particular the forward operator and
product are invertible at the auxiliary origin there, the operators
are smooth near zero, and adjacent chambers satisfy the wall relations
in `RegularData`. The existence of the displayed fraction after
cancellation is an explicit input concerning regularity in the inducing
parameter. It is stronger than pointwise continuity.

The statement concludes that every block weight is continuous and the
auxiliary sum converges to it at every $\mu\in S$. The convergence uses
`WeightedReal.RegularWeightStatement`. The fraction permits evaluation
also at exceptional $\mu$, without taking inverses of singular
intertwiners there.

## Assembly and trace

`CompatibleBlocks` requires each pair of vectors in $V$ to lie in a
common block and the block actions to agree on intersections for
$\mu\in S$. The statement gives a unique family of linear endomorphisms
$W(\mu)$ of $V$ acting by these blocks at **every** $\mu$. This uses
finite-dimensional continuity on each pair of blocks. For instance,
the difference of the two images of a common vector can be tested by
any algebraic linear functional on $V$, whose restriction to each block
is continuous. This avoids a topology on the full space $V$.

The ambient group $G$ is Hausdorff, totally disconnected and locally
compact, with Borel measurable structure and a fixed left Haar measure
$dg$. `InducedAction` supplies admissible actions $\rho_\mu$ of $G$
and origin operators $A_\mu$. In the origin chart $g\delta$ the action
is $\rho_\mu(g)A_\mu$, with the twisting phase of $\delta$ included in
$A_\mu$. `integrated` gives the finite-rank operator
$T_\mu(f)=\rho_\mu(f)A_\mu$, where $\rho_\mu(f)$ integrates $f$ against
the action with measure $dg$. The tests are `SchwartzBruhat G`.
`Factors` requires for each $f$ a single block and maps $U_\mu:V\to H$
with $T_\mu(f)=jU_\mu$ for all $\mu$ and continuous compression
$\mu\mapsto U_\mu j$ in operator norm.

For every family $W$ as above, `InducedAction.weightedCharacter` is
`BaseChange.twistedDistribution` with twisting operator $A_\mu W(\mu)$.
It is linear in $f$. The asserted trace formula is
$$
 J(\mu,f)=\operatorname{tr}_V(T_\mu(f)W(\mu))
 =\operatorname{tr}_V(W(\mu)T_\mu(f))
 =\operatorname{tr}_H(W_H(\mu)U_\mu j).
$$
The last equality holds for every indicated factorization through
a block. The first two traces are algebraic finite-rank traces. The
last is `WeightedReal.weightedBlock`. At a parameter with $A_\mu=1$
the result gives the untwisted formula
$\operatorname{tr}_V(W(\mu)\rho_\mu(f))$. This comparison assumes the
identity origin action.

## Imaginary twists

The finite-block formula gives continuity of $J(\mu,f)$ in $\mu$ and
integrability of $e_{-X}(\mu)J(\mu,f)$ for probability additive Haar
measure on the compact torus. For an ambient chart $C$ with heights
in $\Gamma$ and a homomorphism $\iota$ from its imaginary torus to that
of the Levi, `AmbientTwists` requires the shift by $\iota\nu$ to twist
$\rho_\mu$ by the character of the linear part of $C$ and multiply
$A_\mu$ by $e_{C.\mathrm{origin}}(\nu)$. It also requires this shift to
preserve $S$ and both intertwiner families there. The conclusion is
invariance of $W$ under the shift and `CentralEquivariant` for $J$.
On an ambient height slice $y$ the character and origin phase combine
to multiply the trace by $e_y(\nu)$.

This file states the implication for supplied actions, compatible blocks
and factorizations. It does not construct parabolic induction, establish
the pole cancellation for standard intertwiners, or assert parabolic
independence or descent. The block presentation is a way of performing
the finite-rank trace calculation in §2.7. It uses no infinite sum over
compact types.
