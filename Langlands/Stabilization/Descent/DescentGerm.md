# The local constant and changes of normalization

`DescentGermStatement` treats the normalization calculation in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, VII.5.7, pp. 825–826, and the effect on the products in VII.5.9, pp. 831–833, used in VII.7.2, p. 873.

`DescentGerm` restricts the twisted and descended transfer factors to matching regular tuples approaching the origin along a nontrivial filter. Both factors are units on these arguments. At an infinite place `Y` gives the argument of the continuous linear functional in the archimedean correction. At a finite place one uses a zero functional and a constant zero argument. The real vector space `E` only records the exponential correction.

The input `Law` is the local comparison of VII.5.7 (i) or (ii), with constant $\delta$. Its existence for the geometric factors is the local descent result cited there. The first conclusions recover $\delta$ uniquely from the limit of the ratio and remove the exponential exactly when the functional vanishes on the chosen family. For (iii) the two inputs are the change of hyperspecial normalization $\Delta'=\omega(h)\Delta$ and the comparison with constant one for the replaced normalization. They imply $\delta=\omega(h)^{-1}$.

`Change` uses a common nontrivial filter mapping to both families. On that filter the new twisted factor is $t$ times the old one and the new descended factor is $s$ times the old one. The two exponential corrections may differ. The constants satisfy $\delta's=t\delta$. The last assertion multiplies this relation over a finite set of places. It is the scalar calculation for a change of matching arguments or normalization, conditional on the given local factor comparisons.
