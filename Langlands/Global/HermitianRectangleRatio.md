# The covolume ratio from a measured rectangle

Fix a rational division algebra with involution of the second kind, an invertible symmetric coefficient $a$, a normalized frame family with adelic fibers $\xi_i$, and an ambient Haar measure $\mu$. Write $D$ for `frameUnitaryDomain`. At either $i=0$ or $i=a$, `IsNormalizedFrameFamily.rectangle_ratio` proves
\[
  \mu(R)\,\kappa(F) = \mu(D)\,\kappa(E)\,\xi_i(W).
\]
Here `IsMeasuredFrameRectangle` identifies a measurable group with the stabilizer via a measurable injective homomorphism, with a bi-invariant s-finite measure $\kappa$ and a finite-mass fundamental domain $F$ for the pullback of the rational subgroup. The orbit rectangle $R$ has sides $E$ in the stabilizer and $W$ in the frame space. The ambient and product masses are both finite and positive.

This is a change of normalization in `HasFrameOrbitRectangle`. Multiply $\kappa$ by $s=\mu(R)/(\kappa(E)\xi_i(W))$. Absolute continuity preserves the fundamental domain, and `ae_adelicFrameOrbit` supplies conullness. Take the other distinguished level from `distinguished_rectangles` in `HermitianZeroLevelVolume`. Then `distinguished_masses_of_stabilizers` identifies the rescaled domain mass with $\mu(D)$ after conversion to real numbers. Both masses are finite, so conversion back and multiplication by the denominator give the claimed equality.
