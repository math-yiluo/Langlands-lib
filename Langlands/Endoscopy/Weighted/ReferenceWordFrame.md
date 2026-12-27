# Transport of the original pinning words

The comparison of normalizations in Mœglin–Waldspurger I.6.3 (13), p. 164, motivates comparing the original torus representatives at a common action. This module derives an elementary change of coordinates for the cochain and the point together.

A `WordFrame` presents the cochain by two normalizer words and a conjugator $g$. It presents the point in adjoint coordinates by $\pi(g)s\theta(\pi(g))^{-1}$. The action on the simply connected torus is conjugated by the first word. `restrictTo` allows a further change of acting group. A `Transport` carries the words, torus embeddings, projection, twist and origin to their counterparts and changes the transported conjugator by left multiplication by the image of $u$ in the target torus.

`Transport.cochain` applies `normalizerRatio_boundary` to obtain the extra factor $u^{-1}\sigma(u)$. `Transport.point` moves the torus element past the transported point and uses the target differential to identify the extra factor with $d u$. Injectivity of the two embeddings gives equality in the respective tori. Thus `Transport.boundary` proves that the new representative is the pushed representative times the total boundary of the same $u$.

`SignedAction.Words.frame` restricts signed words to their reference action given the adjoint data. `geometricFrame` derives these data from `TwistedCoordinates` and placement of the twisted point. It uses the chart at the chosen twisted origin and the inverse of the projected conjugator in twisted conjugation. Commutativity with the torus changes the order of the two factors of the differential.
