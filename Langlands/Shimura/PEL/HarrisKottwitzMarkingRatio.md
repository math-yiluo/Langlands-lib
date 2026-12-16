# Comparing two rational polarizations

Given a rational isomorphism $e:X\to Y$ of the underlying abelian schemes, `VirtualDatum.polarizationRatio` is the automorphism $z=\lambda_X^{-1}e^*\lambda_Y$ in the isogeny category. The definition uses `DualWitness.rationalPolarizationIso` and `DualWitness.rationalMapIso`. The identity $\lambda_X z=e^*\lambda_Y$ follows by cancellation.

Suppose $e$ intertwines Frobenius and the algebra action and the Frobenius multipliers agree. `polarizationRatio_intertwines` proves that $z$ commutes with both actions. For Frobenius, pull back each form along Frobenius. Both forms scale by the same multiplier, so one can cancel the dual Frobenius and $\lambda_X$. For the algebra action, `DualWitness.rationalPullback_adjoint` transports the prescribed adjoints to the pulled back form. The adjoint identity for $\lambda_X$ and cancellation give the claim.

For a `VirtualReference` with underlying object $X$, `existsUnique_ratio` applies `exists_unit_of_intertwines` to $z$. The pulled back form is thus the change of $\lambda_X$ by a unit of the Frobenius field. Faithfulness of the field action and `changeForm_injective` give uniqueness for this $e$. The identification $e$ is an input. No local conditions on the resulting unit are asserted here.
