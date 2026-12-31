# Signed transfer for smooth adelic tests

`SmoothTransferStatement` is a conditional form of the orbital comparison in Kottwitz, *Stable trace formula: elliptic singular terms* (1986), §9.3, pp. 392–393, equation (9.3.1), using the product normalization of §6.10. It compares a single pair of classes presented by `SemisimpleDatum` on both sides, with affine locally finite type groups and right invariant adelic Haar measures. Both classes have adelic points through the measure systems in the hypotheses. In particular the statement applies only where these presentations and systems are available.

Take smooth adelic tests $\varphi,\psi$ in the sense of `IsAdelicTestFunction`, and quotient measures from $m,n$. The hypothesis `IsSliceTransfer` fixes two families of unit subgroups. For arbitrarily large finite sets $S$ of places, ordered by inclusion, it requires systems `OrbitMeasureSystem` on the two classes at this same level with these subgroups and the given adelic quotient measures. For these systems write $d_v$ for the local signed distribution on the source weighted by $\Delta_v$ and $e_v$ for the local signed distribution on the target with trivial weight. The required local equations are as follows.

* At each place outside $S$, the values of $d_v,e_v$ on the respective unit indicators are equal.
* On $S$ the two tests restricted by insertion of identity elements outside $S$ satisfy `HasSliceMatches` for the families $d_v,e_v$. Thus there is a chain of continuous compactly supported tests changing one variable at a time, with equality of the local signed values for each fixed choice of the other variables.

On the source let $\omega_b$ be the projected adelic obstruction character for each matching class $b$ under the supplied component comparison and evaluations. For parameter $\kappa$, assume `IsObstructionNormalization` for $\Delta$ with these data. Then, for arbitrary representative systems on both sides,
$$
 \operatorname{SO}_{q}(\psi)=\sum_b \omega_b(\kappa)e(b)O_b(\varphi).
$$
Here `stableOrbitalSum` includes the signs of the target classes. The tests need no pure tensor decomposition. The statement concerns the passage from local equations to the adelic equality. It presupposes local matching on slices and the compatible systems at cofinal levels, and gives no existence theorem for a smooth transfer partner.
