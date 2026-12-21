# Transfer on geometric distributions in Haar coordinates

This is the finite-sum consequence of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, I.5.7–8
(pp. 132–138), for the nonarchimedean [local parameters](LocalParameters.md).
The source and stable spaces use [finite rational orbit support](FiniteOrbits.md)
as in I.5.1, I.5.4 and I.5.6. All maps use fixed Haar measures.

Let $L$ be a simultaneous matching map on the local quotients, and
$L_e=\mathrm{pr}_e L$. For an injective $L$, `sum_with_support` gives

$$
\delta=\sum_e L_e^*\delta_e
$$

for every geometric source distribution $\delta$, with geometric stable
summands over the same finite set of parameters. Indeed, the invariant
source parameter takes finitely many values on the rational orbits supporting
$\delta$. Apply [surjectivity on those fibers](Transpose.md). If every target
fiber downstairs lies in finitely many rational orbits, the resulting
summands are geometric. This argument needs no orbit bound on source fibers.

To define each transpose on the *entire* stable geometric space, `OrbitConditions`
also requires rational invariance of the target parameters on all points
and finite rational orbit support of every source fiber. `transfer_mem` takes
a finite set of parameters supporting a stable distribution, applies the
restricted transpose there, and uses the source fiber condition.
`transfer` is the resulting linear map and `geometricSum` their finite sum.
`geometricSum_surjective` uses the preceding decomposition, and
`exists_geometricSum` obtains the injective matching map from the supplied
`NonarchimedeanStatement` of I.4.11(i).

The hypotheses on the parameters and their fibers are explicit. In
particular, identification of those fibers with the prescribed semisimple
support sets is a further geometric condition.
