# Descent on the lower closure of the inducing support

`Langlands.Endoscopy.Archimedean.CompactTransfer.compactInterpolation` proves `CompactInterpolationStatement`. The argument follows Delorme–Mezo, §7, (7.11), pp. 366–367 (`delorme-mezo-2008-twisted-invariant-paley-wiener`) and the projection argument of Mœglin–Waldspurger, vol. 1, IV.2.9 and IV.3.4, pp. 456, 461–462 (`moeglin-waldspurger-2016-twisted-stabilization-1`).

## A fixed bound throughout the induction

`Interpolation.realize` fixes the finite lower closure $\bar s$ of the prescribed support $s$ and the union of the two compact type sets over all of $\bar s$. The induction ranges over lower subsets $t\subseteq\bar s$, always with that same compact bound. At $t=\varnothing$ the zero test realizes the desired transform.

For nonempty $t$, take a maximal $\delta\in t$ and apply the single-block hypothesis to the test $u$. The resulting $h$ agrees with $u$ on $\delta$. If any coordinate of $h$ is nonzero, the detection hypothesis puts its inducing label in the occurrence set of a lowest type of $\delta$. The order hypothesis makes this label at most $\delta$, hence in $t$. Thus $u-h$ is supported in $t\setminus\{\delta\}$, which remains lower by maximality. Realize the transform of $u-h$ by induction and add $h$ back. Monotonicity of the two isotypic sums and their closure under addition keep the result within the original compact bound.

For the other direction, take the union of the occurrence sets of the allowed left types. Detection shows that all coordinates outside that finite union vanish.

## Changing labels and projecting to stable classes

`SupportLink.comparison` sends either finite bound to the union of its finitely many finite sets of related labels. The nonvanishing implications give the requisite support containment. When replacing a test while preserving its inducing transform, apply the implication for elliptic coordinates to the difference of the two tests. All elliptic coordinates of that difference vanish.

For a stable projection, a finite ordinary bound $s$ gives the stable bound $q^{-1}(s)$ by the vanishing hypothesis and finiteness of the fibres. Conversely, for a finite stable bound $t$, choose the ordinary compact bound corresponding to $q(t)$. Lift a stable class to an ordinary test, cut its transform to $q(t)$ and realize the cut by an ordinary test with that compact bound. At a stable coordinate over $q(t)$, apply the vanishing hypothesis to the difference of the new and original tests. At every other coordinate both stable transforms vanish. Passing to the class of the new test gives the required representative.
