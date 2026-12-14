# Transfer of traces on tests supported over regular powers

This gives the direction from a character lift to a normalized local trace identity for explicit star pullbacks. It is derived from the character formula in `KPCharacterLift` and the local change of variables in `KPRegularStarLocalValue`. The identity applies, in particular, to the support condition furnished by `KPFixedCentreRayMatching` for the extra regular place in Flicker–Kazhdan, *Metaplectic correspondence* (1986), §§19–20.

Let $F$ be a nonarchimedean local field of characteristic zero. Given Haar measure $\nu$ on the cover, choose ordinary Haar measure $\mu$ agreeing with $\nu$ on small open sheets of the projection. Suppose $\widetilde\pi$ lifts $\pi$ in the sense of `IsKPCharacterLift`, and write $d$ for `kpCharacterLiftConstant F r n c`. If $\widetilde f$ is supported over regular semisimple $n$th powers and $f$ is a Schwartz–Bruhat function given by its star pullback, `kpTrace_of_characterLift` proves

$$
\operatorname{tr}\widetilde\pi(\widetilde f;\nu)
 = |n|_F^r d^{-1}\operatorname{tr}\pi(f;\mu).
$$

Here the support condition requires actual powers before multiplication by any central scalar. The ordinary measure is independent of the representations and the test functions.

The proof uses an auxiliary algebraic distribution. The map `kpStarPullbackLinear` from `KPRegularStarDual` takes values in the space of all complex functions. Extend the ordinary trace linearly from Schwartz–Bruhat functions to that whole space, compose with the pullback and multiply by $|n|_F^r d^{-1}$. The resulting `exists_kpStarDistribution` agrees with the required functional wherever the pullback is Schwartz–Bruhat. Reindexing the finite coefficient sum gives its transformation under left translation by each kernel element, independently of the extension chosen.

At the star image of $x$ with $x^n$ regular, `kpRegularStarLocalValue` computes the auxiliary distribution's local value. The needed pullbacks exist by regular star continuity and the compactness result used in `kpStarPullback_mem`. Cancelling the power-map factor and the nonzero Weyl factor gives exactly the covered character value by the lift identity. Each other point over $x^n$ differs by a kernel element. The two distributions have the same scalar transformation law, so their local values agree there too. Equality on the test follows from `eq_of_hasLocalValue_of_support`.
