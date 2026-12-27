# An integral chamber next to the wall of a first root

The normalization comparison in Mœglin–Waldspurger I.6.3 (13), p. 164, motivates the use of individual reflection tests. This module derives the chamber needed for such a test on the indivisible restricted directions.

Fix a positive direction $i$. For every other positive direction $j$, `separate` finds a cocharacter killed by $i$ and not by $j$. Otherwise, for a cocharacter $x$ with $i(x)>0$, applying $j$ to $i(y)x-i(x)y$ gives proportionality. The norm character of $i$, multiplied by a positive integer, then lies on the two positive rays of $i$ and either $j$ or $-j$. Uniqueness of the indivisible direction contradicts distinctness or positivity. The possibility $j(x)=0$ contradicts nonvanishing of $j$.

`wall_exists` combines these separating cocharacters by finite induction. When a new root vanishes, add a cocharacter separating that root to a sufficiently large positive integer multiple of the old point. Previously nonzero evaluations remain nonzero. This gives an integral point on the chosen wall away from all the others.

`adjacent_exists` adds a point on the positive side to a large multiple of this wall point. One integer bound controls the evaluations of both the added point and its image. Thus any action fixing the wall pointwise and negating the chosen functional preserves the signs of all the other evaluations at the new point. `first_chamber` verifies those action hypotheses for the barred coreflection of a first root, using the single and double possibilities for its centralizer root.

`AdjacentChamber.signs` records which original positive representatives are negative at the new point. The chosen index stays positive, is fixed as an unordered pair and is inverted by the reflection. `single` checks the Boolean reorientation formula to prove it is the only inversion in the new chamber.
