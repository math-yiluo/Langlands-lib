# The original and induced intervals of moving unit integrals

The input to both comparisons is `LeviRootRow.MovingValues`. It uses
one modified integral and one root list for the whole interval. The two
comparisons implement the change of starting Levi in Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, II.1.5,
pp. 194–196 and II.1.7 (9)–(11), pp. 202–203. The choice of finite lists
and the comparison with the two graphs are internal.

## Original center

For a `LeviRootCoordinates.Row` $P$, distribution $\gamma$, upper Levi
$H$ and a root row ending at $H$, `originalMoving` uses the sublist
`P.InLevi γ H`. Its values are the $J_R^H$ of the inductions to $R$ of
the shifted input. The unshifted value is given by `P.form H`.

`original_of_moving` proves membership in `originalPairs`.
`LeviRootRow.fromBottom` identifies the optional proper terms with the
closed interval by sending the extra index to the bottom Levi. There the
coefficient is one and `P.unit` identifies the induced value with the
original value. For all indices `Row.original` filters the roots to $H$
and `signedBasis` writes the coefficient as a moment. The relative space
of the bottom is zero, so its orthogonal complement imposes no further
condition. This gives exactly the weights required by `MovingValues.pair`.

## Induced center

For an invariant cut let $V_R$ denote the relative space of $R$. Fix
$L\le R\le H$ and an integral basis at $L$. The distinct restrictions
of the characters in the list for $R$ form a sublist of those for $H$.
Conversely, let a character from $H$ restrict to a vector in $V_R$.
By `Characters.projection`, its original vector differs from that
restricted vector by a vector of $V_L\subseteq V_R$. The original index
therefore qualifies for the list of $R$ and gives the same restricted
character. This proves `mem_restrictedList`.

`onFlat_inclusion` applies the fiber formula to the inclusion of lists.
Each contributing fiber is a singleton. Thus `smallerCoefficient_upper`
computes the moment on $V_R\cap V_L^\perp$ with the list of $H$ and a
single scalar function on restricted characters.

`Stages.movingPoints` uses that common list for points on $L$ and the
maps of induction and translation specified by the stages. Consequently
`movingPoints_subset` gives `pointValues` with the required coefficients
for each $R$. By `detected_of_moving` it suffices to test vanishing of the
constant term on points satisfying this one moving calculation. The
existence of the charts, the value normalizations and the detection
hypothesis remain explicit inputs.
