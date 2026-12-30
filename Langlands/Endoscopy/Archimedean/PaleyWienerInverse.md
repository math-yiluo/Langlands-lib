# Continuity of the inverse on Weyl invariants

This is a derived topological step toward the homeomorphism of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, IV.1.4, p. 433. Let $L$ be a finite set of Levi indices with Paley–Wiener data $P_a$ for each index. Let a finite group act by continuous complex linear automorphisms on the product of the corresponding inductive limits. Give the invariant subspace its subspace topology.

Let $Y$ be a complex topological vector space, locally convex over the reals with compatible scalar actions. Suppose it is covered by the images of countably many continuous complex linear maps from Fréchet spaces, in the sense of `Langlands.Analysis.FrechetStages`. For instance the projections of fixed compact support stages in `GeometricTransfer.ArchOrbital.TestStages.quotient` give such a cover for an orbital quotient.

`PW.Levi.InverseContinuityStatement` concerns a complex linear equivalence $\Phi$ of $Y$ onto the invariant subspace. If each scalar evaluation of $\Phi$ at a Levi, an elliptic index and a complex parameter is continuous on each covering stage, then $\Phi^{-1}$ is continuous. This conclusion requires neither a prescribed support radius for the inverse nor a hypothesis that the topology of $Y$ is final for its covering stages. The algebraic equivalence itself is an input to the criterion.
