# Patching source orbital evaluations

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
I.4.2, pp. 76–78, reduce lifting from the cuspidal pieces to a local
assertion by a partition of unity (p. 78, before (3)). This module isolates
the patching argument for the source quotient with a given space of
parameters. It does not construct the local solutions in (3).

An `OrbitParameter` is a continuous map from the rational points of the
twisted space in the chosen coordinates to a space $T$, constant along
rational twisted conjugacy classes. `OrbitParameter.pull` takes the inverse
image of a clopen in $T$, giving a saturated clopen cut. For any class of
source tests, `support` bounds the parameters of all its nonzero regular
orbital evaluations by a compact set. Choose a representative and take the
image of its closed support. Outside that image the weighted integrand
vanishes at every representative of the orbit quotient, including the case
where the character forces the orbital evaluation to be zero.

Suppose $T$ is zero-dimensional. `glueEvaluations` handles any family of
complex linear evaluations equipped with operations cutting them by clopens
of $T$. Its specialization `OrbitParameter.glue` prescribes complex values on any
indexed family of regular points, with repetitions allowed. Assume the
parameters of the nonzero values lie in a compact set and that around each
parameter one quotient class realizes all the prescriptions there. Refine
these open neighborhoods by clopens and take a finite cover of the compact
set. Starting with zero, for each new clopen add the projection of the
difference between its local solution and the accumulated class. The result
agrees with that solution on the new clopen and is unchanged elsewhere.
Induction gives the prescribed values on the union and zero at the remaining
indexed points, where the prescriptions also vanish. No values are required
at points outside the indexed family.
