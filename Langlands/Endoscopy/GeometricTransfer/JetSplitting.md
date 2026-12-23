# Continuous splitting on closed coefficient spaces

This module proves the homeomorphism step of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, I.5.9 (3), p. 139, for `JetModel` spaces. It uses the duality of `JetDual` and requires no countability restriction on the coefficients.

Let $P,Q$ be closed coefficient spaces and let $P',Q'$ denote their continuous duals. For any algebraic linear map $s:P'\to Q'$, `preadjoint` associates to $y\in Q$ the unique $x\in P$ with
$$
 f(x)=s(f)(y) \qquad(f\in P').
$$
Existence follows from `JetModel.realized`, and the coefficient functionals separate points. The displayed equality gives linearity. Taking the individual coefficients for $f$ proves continuity into the product of lines, hence into $P$ by its embedding. `pull_preadjoint` identifies the transpose with $s$.

For a continuous injection $L:P\to Q$ that is linear, `JetDual.pull_surjective` gives an algebraic section of pullback. Its preadjoint is a continuous linear left inverse of $L$ by `exists_retraction`. Since $Q$ is Hausdorff, `closedEmbedding` follows. `equivRange` gives the continuous linear equivalence onto the image with its subspace topology. Identifying that image with a system of endoscopic equations is a separate matter.
