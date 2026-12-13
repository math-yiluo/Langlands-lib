# Partner projections from a scalar trace and an unramified map

`PartnerProjection.ScalarTrace` means that the sum of a coefficient tuple and its conjugate is a scalar from the ground ring, common to all indices. This holds when conjugation is involutive and every fixed tuple is scalar. For a finite family it persists under scalar extension by distribution of tensor products over finite products and induction on tensors.

`nonempty_of_unramified` assumes scalar trace and a map from one formally unramified coefficient algebra of essentially finite type to a domain. The map must distinguish some tuple from its conjugate. Extend the graph idempotent supplied by `exists_evaluation_element` by zero at the other indices. Multiplication by this element $e$ agrees with evaluation followed by scalar multiplication on $e$.

The conjugate evaluation kills $e$, since otherwise applying it to the multiplication identity and cancelling would make the two evaluations agree. The trace of $e$ is scalar, and its evaluation is therefore $1+0=1$. Thus conjugation takes $e$ to $1-e$, giving the required partner projection on the extended coefficients. This argument uses no division by two.
