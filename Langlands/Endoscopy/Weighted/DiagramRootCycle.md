# Root cycles on the invariant lattice

`DiagramRootCycle` records a based automorphism of a reduced root datum. The restricted root types used in Waldspurger, *À propos du lemme fondamental pondéré tordu*, §§5.2–5.3, pp. 148–151, are described in *L’endoscopie tordue n’est pas si tordue, intégrales orbitales*, §3.3. Here the restriction is taken on the invariant cocharacters of the automorphism itself. The argument generalizes the orbit calculation of `DiagramRestrictionFibre` and `DiagramAdjacentPair` to this setting, without a quotient torus or an order bound on the action on the centre.

`regular` takes the sum of positive coroots. The based action fixes it, and every root takes a nonzero value on it. Thus the sum of the roots over any orbit is nonzero, since they agree on invariant cocharacters.

`column_pos` applies the positive root form to that sum. All column sums of the Cartan pairings within the orbit are equal by cyclic permutation. If they were nonpositive, expanding the form would contradict positivity. `corootSum` is the sum of the distinct coroots in the cycle. It is invariant, so all roots in the orbit take the same value on it. Summing by columns shows that this common value is positive.

Suppose that on invariant cocharacters the root $j$ is a positive integral multiple of $i$. Evaluating at `corootSum i` gives a translate $b$ of $i$ with $\langle j,b^\vee\rangle>0$. If the multiple is one and $j\ne b$, then $j-b$ is a root vanishing on the regular invariant cocharacter. This proves `sameCycle_iff`, which identifies the fibres of restriction with the cycles.
