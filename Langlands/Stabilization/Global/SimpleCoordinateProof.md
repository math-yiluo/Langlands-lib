# Lifting a fixed class by induction on the Levi degree

`simpleCoordinate` proves [`SimpleCoordinateStatement`](SimpleCoordinate.md). It implements the filtration argument for the image on one coordinate, motivated by Arthur, *The Endoscopic Classification of Representations*, §2.1, (2.1.11), pp. 61–62, with the hypotheses and Haar coordinates of `SimpleCoordinate`.

Write $e$ for the chosen elliptic index. The comparison equations put every transferred class at $e$ in the fixed space. For the other inclusion it suffices to lift fixed classes below degree $n$, for arbitrary $n$, since the Levi degrees are bounded.

At degree zero all relevant restrictions vanish. The irrelevant ones vanish by `SimpleRestrictions`, so the chosen class is stable cuspidal. Put it in the $e$ coordinate and put zero at the other elliptic coordinates. This family lifts by the top cuspidal hypothesis.

For the step from $n$ to $n+1$, take a fixed class below $n+1$. For each representative Levi of degree $n$ prescribe a value at every pair over it. Use the given class's restriction if the pair occurs at $e$, and zero otherwise. The agreement condition makes this prescription independent of the occurrence. The leading condition makes every prescribed value fixed and cuspidal. Proper lifting gives a cuspidal source class for each of these Levis, and the source grading realizes them simultaneously as constant terms of a class below $n+1$.

Subtract its transfer at $e$. The difference is still fixed. By comparison its restrictions in degree $n$ vanish, and higher restrictions still vanish because the new source class has zero constant terms there. Lift the difference by induction and add back the subtracted source class.

Finally take a stable slice, lift the corresponding fixed class, and choose a test representing the preimage in the source quotient. `Realizes` supplies a source slice with its matching rows. The transfer equations give equality with the stable slice evaluations at every index, as required for `OrbitalPair.Lifts`.
