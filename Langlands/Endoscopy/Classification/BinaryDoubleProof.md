# Proof of the splitting for invariant characters

`binaryDouble` proves `BinaryDoubleStatement`. On a universe lift of the
complex line take the scalar action of $\chi$ and let $\epsilon$ act by
$s=1$ or $s=-1$. Invariance and $s^2=1$ give the relations required by
`IndexTwo.extend`. The open kernel gives smoothness, and the dimension
gives irreducibility and admissibility. Transport to the chosen model of
the resulting isomorphism class preserves both scalar actions. Applying a
line coordinate to the action of $\epsilon$ shows that the two classes differ.

For an arbitrary labeled extension $(\pi_s,V_s)$ choose a linear coordinate
$e_s:V_s\simeq\mathbf C$. The inclusion and projection are

$$
 (I_s v)(x)=e_s(\pi_s(x)v),\qquad
 P_s f=e_s^{-1}\left(\frac{f(1)+s f(\epsilon)}2\right).
$$

The subgroup acts on $V_s$ by $\chi$, giving covariance of $I_s v$.
An open stabilizer of $v$ fixes this function under right translation.
The representation law gives intertwining for $I_s$ and the claimed
left translation formula. For $P_s$, right translation by $t\in U$
multiplies both coordinates by $\chi(t)$, using invariance in the second
coordinate. Right translation by $\epsilon$ exchanges the coordinates.
`IndexTwo.map_of_epsilon` extends these checks to the entire group.

The two coordinates of $I_s v$ are $e_s(v)$ and $s e_s(v)$. Substitution
proves retraction and vanishing of the cross terms. Reindexing the sum by
`Bool` shows that $\sum_s I_s P_s f$ agrees with $f$ at both $1$ and
$\epsilon$. Covariance on the two cosets gives equality everywhere.
