# Descent to the connected centralizer of a common Cartan element

Let $s$ belong to two theta-stable Cartan subgroups $H,H'$ of $G_0={}^{0}G$ in the connected-real-points setting. Write $L=Z_{G_0}(s)^\circ$ for `cartanDescentGroup` and $U=H\cap L$ for `cartanDescentSubgroup`, considered as a subgroup of $L$. `IsCartanDescentMeasure` asks for a nonzero Borel measure on $U\backslash L$ which is finite on compact sets and invariant by right translations. For such a measure $\eta$, `cartanDescentIntegral` is the Bochner integral

$$
\int_{U\backslash L} F(\operatorname{Ad}(l^{-1})Y)\,d\eta(Ul),
\qquad Y\in\mathfrak h\cap{}^0\mathfrak g.
$$

The definition evaluates at a chosen representative. Multiplication on the left by $U$ leaves the value unchanged by the definition of the Cartan subgroup. The test $F$ is defined on the ambient real algebra.

`CartanCentralizerDescentStatement` takes compatible quotient measures on $H\backslash G_0$ and $H'\backslash G_0$. It asks for measures $\eta,\eta'$ as above such that every smooth compactly supported group test $f$ admits one smooth compactly supported $F$ giving both orbital integrals. In the first Cartan, for all sufficiently small $Y$ with $s\exp Y$ regular, the displayed integral equals the Cartan orbital integral of $f$ at $s\exp Y$. The second identity uses the primed data. The neighborhoods can depend on $f$. No condition on the number of singular root pairs is imposed.

This is an internal generalization of the geometric step described in `SemiregularOrbitalDescentStatement`. It is motivated by the exponential transport in `UnitaryCentralizerExponentialDescent`. A transverse cutoff with fiber integral one on the relevant conjugators permits integration in two stages. Averaging $f$ against this cutoff after conjugation of $s\exp X$ gives a common test in the centralizer variable $X$. Uniform control of the transverse conjugators and of logarithms on the slice is needed to localize this test. Using $L$ allows the component factors from each Cartan to enter the normalization of its quotient measure. This module states the comparison and does not prove it.
