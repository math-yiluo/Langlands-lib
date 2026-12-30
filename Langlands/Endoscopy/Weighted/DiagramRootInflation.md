# Inflation to a larger splitting field

This is the inverse construction to `DiagramRootChart.descend`. It lets a finite splitting chart used in the Lie transfer factor also serve for root tests on geometric points, such as the torsion part in Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.4.

Suppose the quotient torus splits over a Galois extension L of F and K is an extension of L over F. `DiagramRootChart.inflate` extends the character coordinates to K and lets automorphisms of K over F act through restriction to L. The character comparison in a tower gives the duality equation. The orbit norm and period conditions are unchanged.

When K is also Galois over F, `descend_inflate` and `inflate_descend` give both inverse laws for charts. The proof compares the character equivalences and the actions, using surjectivity of restriction for the identity over L. Over normed fields `DiagramLeviRoots.inflate` preserves the root inclusion, the coroot map and all barred matches. A witness for symmetry over K restricts to a witness over L, which ensures the root remains in the Levi.
