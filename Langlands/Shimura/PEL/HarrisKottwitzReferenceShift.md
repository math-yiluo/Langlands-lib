# Frobenius shifts of reduced reference coordinates

This internal comparison transports the chart reduction in `HarrisKottwitzReferenceReduction` along arithmetic Frobenius. `referenceFrob` acts on the reference lattice by applying the field automorphism to coefficients. It is surjective because its iterate at the extension degree is the identity. Its iterates act on integral scalars by the same iterates of `integerFrob`.

`ReferenceGenerator.shiftedReduction` at $s$ reduces the vector after applying this operator $s$ times. Its values span, the scalar map becomes chart reduction after $s$ iterates of `integerFrob`, and the left order action is unchanged because its coefficients lie over the base field.

The matrix bounds persist under twisting by Frobenius because the test order is Frobenius stable and the scalar $p$ is fixed. For $y=p\Phi_\delta(x)$ integral, `ReferenceGenerator.shifted_phi` computes the reduction of $y$ at shift $s$ as the reduction of $x$ at shift $s+1$ times the test reduction of the scaled inverse of the $s$th twist of $\delta$. This follows by applying Frobenius to the product defining virtual Frobenius and then using `reduce_right`.

Finally `hasHodgeTranslate_of_iterate` pulls a Hodge translate back from any nonnegative iterate of the twist. For one step, a witness $y$ at the twist of $\delta$ gives the witness $\delta y$ at $\delta$ by the twisted conjugation formula.
