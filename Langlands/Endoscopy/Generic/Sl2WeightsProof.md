# Lifting highest vectors through powers of the raising operator

`sl2Weights` proves `Sl2WeightsStatement`. Induction with the commutator
relations gives
$$E^{k+1}L=LE^{k+1}+(k+1)(H-k)E^k.$$
Set $A_k=\ker E\cap\operatorname{im} E^k$ and let $S_k$ be the sum of
$\ker E\cap W_j$ over integers $j\geq k$. For $x=E^kv\in A_k$, the formula
shows that $(H-k)x\in A_{k+1}$. Downward induction from nilpotence yields
$A_k\subseteq S_k$. Indeed every element of $S_{k+1}$ is the image under
$H-k$ of an element of $S_k$, since $H-k$ acts on $\ker E\cap W_j$ by the
coefficient $j-k$, which is invertible for $j>k$. Thus one can subtract an
element of $S_k$ from $x$ to leave a highest vector of weight $k$.

Write $T$ for the sum of all integral weight spaces. The commutator with
$H$ shows that $L$ lowers weights by two. Induction gives $S_k\subseteq
E^kT$. For the induction step, if $x=E^kv$ is a highest vector of weight
$j\geq k+1$ with $v\in T$, then $E^{k+1}Lv=(k+1)(j-k)x$. Both factors
are nonzero. For $x\in\ker E^{k+1}$, lift $E^kx\in A_k$ through $E^k$
from $T$ and subtract that lift. The result lies in $\ker E^k$, so every
kernel of a power of $E$ lies in $T$. Nilpotence now gives the spanning
property.

At $k=1$ the filtration also gives $\ker E\cap\operatorname{im} E\subseteq S_1$,
so this intersection lies in the sum of the strictly positive weight spaces.
Independence follows from distinct eigenvalues. As $\ker E$ lies in
$S_0$, the negative weight spaces intersect it trivially. Finally, for
$x\in W_j$ with $j>0$ and $E^{k+1}x=0$, the displayed identity gives
$E^{k+1}Lx=(k+1)(j+k)E^kx$. Subtracting the corresponding multiple of
$ELx$ leaves a vector in $\ker E^k$ of the same weight. Induction proves
surjectivity from weight $j-2$. The commutator with $H$ gives the forward
inclusion.

The module also makes four of these steps public for other proofs, all in
the namespace `Langlands.Endoscopy.Generic.Sl2Weights`:

- `ker_le`: if $E$ is nilpotent, $[E,L]=H$ and $[H,E]=2E$, then $\ker E$
  lies in the sum of the spaces $W_n$ over natural numbers $n$;
- `ker_inf_range_le`: under the same hypotheses $\ker E\cap\operatorname{im}E$
  lies in the sum of the spaces $W_{1+n}$ over natural numbers $n$;
- `raise`: if $[H,E]=2E$, then $E$ maps $W_j$ into $W_{j+2}$;
- `lower`: if $[H,L]=-2L$, then $L$ maps $W_j$ into $W_{j-2}$.

The last two hold over any field.
