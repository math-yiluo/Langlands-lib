# Twisted induction and its phase

`LiftInductionLimitStatement` is conditional on `Induction.DiscreteParabolicChangeStatement`. The latter supplies ordinary unitary intertwiners with strong specialization and a line on which induction is irreducible arbitrarily near the given exponent.

Let $p$ be a unitary normalizer lift with point $\gamma$, for a unitary character $\omega$. Assume `R.IsConnectedRealPoints` and `R.IsInnerType`. Take a parabolic pair $P$ whose Levi is the Levi of $p$, with unitary discrete inducing representation and actual imaginary split exponent $\nu$. Suppose $\operatorname{ad}_\gamma$ is a topological automorphism and acts on the split exponentials by $A\in\mathrm{splitActions}(P,\theta)$ for a Lie algebra automorphism $\theta$. Use the pair $Q$ obtained by moving the regular element of $P$ by $A$. This leaves the split space and the full Levi unchanged.

`IsLimitChange` denotes the strong specialization condition on the ordinary change $J$ from $Q$ back to $P$. `IsLimitInduced` requires the point operator to be $JU$, with $U$ the unitary transport from $P$ to $Q$ specified by the lift, and with such a $J$. Both inductions use $\nu$.

The statement gives a unique twisted intertwiner for each fixed $J$ satisfying this condition. There exists a resulting twisted intertwiner. For any such $T$, another twisted intertwiner $S$ results from this construction exactly when there is a unique $z\in S^1$ with $S=T.\mathrm{phase}(z)$. Here equality concerns the operators on a fixed induced space, before taking equivalence classes of representations.

The construction comes from Waldspurger, *La formule des traces locale tordue*, §2.8, pp. 40–41, for the induction used by Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue* I, IV.1.2, p. 429. The inverse character in the section transport follows the left translation convention explained in `InductionTransport`. The circle assertion is a consequence of strong specialization. It leaves open the choice of a coherent normalization across different inducing data.
