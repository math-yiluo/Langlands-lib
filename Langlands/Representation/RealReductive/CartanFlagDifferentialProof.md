# Solving the linearized flag equations

`cartanFlagDifferential` proves `CartanFlagDifferentialStatement` using `cartanFlagVelocity` in both gradings.

The linearized bracket identity makes $N^{-1}D$ a derivation. It kills the center, and $N^{-1}$ is lower, so the derivation still strictly decreases weights. By the strict part of the velocity theorem with opposite grading, $D=N\operatorname{ad}x$ for a negative vector $x$.

Insert this formula into the linearization of $KT=aK$. Moving adjoints through bracket-preserving units and cancelling $K$ gives
$$
U=T\operatorname{ad}t,\qquad t=K^{-1}V+x-T^{-1}x.
$$
As $T^{-1}U$ is upper, bracketing with $t$ sends the zero root space into nonnegative weights. The velocity theorem implies $t$ itself has nonnegative weights. Consequently $P(t-x)=-x$ and $K(1-T^{-1}P)(t-x)=V$. The assumed determinant condition and invertibility of $K$ make this last operator an isomorphism, so $z=t-x$. Substitution gives both asserted formulas.
