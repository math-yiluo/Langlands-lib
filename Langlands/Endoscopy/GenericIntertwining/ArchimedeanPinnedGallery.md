# Pinned normalization from the graded wall tests

The multipliers of [ArchimedeanWallSystem](ArchimedeanWallSystem.md) are products of `ArchimedeanFactors.arthur`. For the pinned calculations of AGIKMS, Theorem 1.8.1 and §2.6, one must account for the shifted epsilon in the normalization conventions of §1.7 and Appendix A.6. This module does that for every direction in a reduced gallery.

For a wall spectrum $L$ with terms $(n,B)$, `shiftedEpsilon` and `pinned` are the products
$$E_L(z)=\prod_{(n,B)}\varepsilon_B(1/2+nz),\qquad P_L(z)=\prod_{(n,B)}\operatorname{inverseArthur}_B(nz)^{-1}.$$
The first is entire by composition and multiplication. `shiftedEpsilon_mul_forward` proves $E_L(z)L.\mathrm{forward}(z)=P_L(z)$ by list induction using `Continuation.epsilon_mul_arthur`. This equality uses the same totalized divisions on each side. A single term of grade one gives the pinned scalar of the split calculation.

`NormalizedBy.scale_entire` multiplies a normalized meromorphic operator family by a scalar meromorphic with regular domain the whole space. The intersection defining the new regular domain contains every imaginary parameter, and scalar multiplication preserves smooth continuity. On the common domain, testing in the compact picture gives the old agreement multiplied by this scalar.

For root data $D$ and a specified unit $k_\alpha$ per oriented direction, `RootSpectrum.correction` is the product of $k_\alpha E_{D(\alpha)}$ on the crossed directions, evaluated on the transported axes of the source label. `correction_entire` uses the wall product lemma with the analytic locus of every factor equal to the whole plane. `correction_mul` identifies the new multiplier with the product of `pinnedFactor`, whose value in the common parameter $t$ is
$$k_\alpha P_{D(\alpha)}(t(H_\alpha)).$$

`pinnedSystem` constructs a `DirectionSystem` from the chosen regular normalizations by this multiplication, keeping the root basis quotient measures. `pinnedSystemOfTests` obtains the normalizations by `RootSpectrum.system_of_tests` and `IntegralSystem.normalization`. Its inputs include a unitary irreducible coefficient, Cartan-paired bases with a nonzero scale, the trace-axis condition and the unnormalized wall tests. The units are input data and can all be one. Determining them for a particular choice of representatives and proving the Whittaker comparisons on individual walls are separate issues.
