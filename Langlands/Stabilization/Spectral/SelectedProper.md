# Proper compressions and Fourier inversion at fixed spectral labels

`SelectedProperStatement` concerns the terms of a `ProperFamily` equipped
with `ProperInputs`. Fix a slice, adelic levels, a finite set of places
$V$, an integrable restricted tensor and a finite set of labels
$(\nu,c^V)$ with distinguished member $s$. The proper classes and the
regular classes for each Levi are given finite enumerations.

For each regular pair $i$ the operator $Z_i(j,p)$ is the proper
component of `piDisc` at label $j$ and frequency $p$. It acts on the
selected subspace in the induced Hilbert space. At each $j$ it is trace
class and for every nonnegative integer $r$ there is a constant $C$ with
$$
\|Z_i(j,p)\|_1 \le C (1+\|p\|)^{-r}
$$
in every Hilbert basis. The statement also gives `TraceNormEstimate`
over the finite label set, including measurability of the trace and
summability of the integrals of the majorants. It imposes no uniform
bound over all infinitesimal characters.

For the integrable restriction of the normalized test to the zero
slice, each `fibreOp` at $s$ is trace class. Its trace is the integral
of the corresponding frequency trace, which is absolutely integrable.
The integral of the proper sum with any realizing transfers and
standard intertwiners is `orbitSum`, with the semistandard weight
multiplied by the Weyl orbit size.

This is a derived analytic assertion for the expansion of Mœglin and
Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
X.5.1, pp. 1204–1206. It gives a fixed-label route to the proper
contribution using compact profiles and Fourier inversion. The
polynomial decay estimates are auxiliary to the expansion.
