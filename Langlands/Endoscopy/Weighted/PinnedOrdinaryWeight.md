# Ordinary class weights at a changed origin

This is an internal comparison for the passage from the covering Levi to the ordinary Lie rows in Waldspurger, *Le lemme fondamental pondéré tordu*, §§5.4 and 6.3. The inverse parameter of the barred row and the inverse in the transporter convention for the ordinary character both occur in `ordinaryWeight`. Applying the evaluation property of the torus class map identifies the resulting character with the pinned target's descended Tate character.

For a transporter `u` to another rational origin, `factor_at_transporter` uses the change of base of the orbit factor. The multiplier is the full value of the pinned orbit factor at `u`. In particular this computation makes no assertion that the multiplier is one.

The geometric orbit is unchanged by the move to the new origin. Extending rational representatives therefore gives representatives for the fixed group there. Separation and coverage give the bijection `classEquiv` to its quotient of rational points. `rationalFactor_eq_weight` uses that the chosen transporter for the quotient class lands in the same rational orbit as the extended representative, applies invariance there, and then applies the change of base computation. The representative family, torus class map and class transporters are inputs.
