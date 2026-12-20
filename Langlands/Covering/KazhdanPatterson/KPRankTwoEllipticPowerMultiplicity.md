# Finite sums over regular elliptic powers

For a field $F$ and a natural number $n$, `IsRegularEllipticPower n c` means that the rational conjugacy class $c$ contains $x^n$ for some $x$ in $\mathrm{GL}_2(F)$ with $x^n$ regular elliptic. For the power of a specified class, `isRegularEllipticPower_iff` checks this using its given representative, by conjugacy invariance. Neither the root class nor the power class can be among the corresponding split classes. Indeed the characteristic polynomial of a diagonal power factors into two linear polynomials.

For $n\ne 0$ with a primitive $n$th root of unity in $F$, `ellipticPowerFibre` consists of all root classes over such a power and is empty on all other classes. `card_ellipticPowerFibre` identifies the preimage of a power class under `kpTraceClassPower` with the set counted by `kpTracePowerClasses.card_roots`. Its cardinality is $n$.

`ellipticRootsOver` takes the union of these fibres over a finite set $S$. Distinct fibres are disjoint because each class has just one power class. Thus `sum_ellipticRootsOver` sums $f$ evaluated at the power of each root class by summing $n f(c)$ over the regular elliptic powers $c$ in $S$. This finite form allows regrouping independently of the choice of a cutoff window.
