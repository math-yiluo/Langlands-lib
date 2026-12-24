# Levi conjugation on the inner radical

Suppose $Q$ and $P$ refine a parabolic $L$ by opposite parabolics $T$ and $T^{\mathrm{op}}$ of its zero Levi, and the lift $w$ from $P$ to $Q$ has representative one. The linear isomorphism `Refines.sumEquiv` sends $(X,Y)$ in the split parts of $T$ and $L$ to their sum $Z$ in the split part of $Q$. This uses the split decomposition for refinement and the equality of the split subspaces. The refinement formula for half sums gives

$$\rho_P(wZ)-\rho_Q(Z)=-2\rho_T(X).$$

The outer half sums cancel and opposition reverses the inner one.

`Refines.jacobian` computes the pushforward of any Haar measure on the inner radical by conjugation by $m\exp Z$, with $m$ in the zero Levi of $Q$. The zero Levi formula for refinements lifts $m$ to an inner zero Levi element. Since $\exp Y$ centralizes the inner radical, the action is that of this lift times $\exp X$. Testing the pushforward on compactly supported continuous real functions, the two change of variables identities in `NilradicalConjugationHaar` give the factor $\exp(-2\rho_T(X))$. The displayed equality identifies this factor with the one in `WeylLift.MeasureLaw`. This calculation takes place before projection to the quotient.
