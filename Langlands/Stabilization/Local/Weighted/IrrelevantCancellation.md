# Transition on one coset

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, II.1.14(iii), pp. 239–242 and 250–256, reduce the nonzero candidates
in the sum over parameters to the coset sum (10). `IrrelevantCoset Y`
specifies the transition data for that sum after identifying tests and
absorbing the common weight of (9) in the linear map `S`.

The group `P` of pairs $(z,\rho)$ maps onto the finite group `Z` of shifts
and onto a finite group `J` controlling the characters. The distribution
$\delta$ is supported at the local filter `L` in the sense of `geometricAt`.
For $x\in P$, `TransitionAt` describes the composite transport $\sigma_x$
in (11) on a test $f$. It evaluates $\delta$ on a test whose orbital values
near the support are those of $f$ multiplied by the character at $q(x)$.
This records the local consequence of the transition calculation through
(21). The function $Y$ satisfies $Y(\pi(x))=S(\sigma_x)$.

`DetectsSupport` distinguishes the two arguments for (22).

* In case (7), `J` is nontrivial and the pairing is injective on it. MW use
  the image in the quotient by the annihilator of the inner class.
* In case (8), `J` maps onto the character group of the finite abelian norm
  quotient `N`. Near the support the obstruction $b(i)$ is nonidentity, and
  the multiplier is evaluation at $b(i)$.

The transition calculation, nontriviality in case (7) and identification of
the obstruction with the norm class in case (8) are hypotheses here.
