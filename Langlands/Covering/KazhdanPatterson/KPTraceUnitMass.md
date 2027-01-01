# Simultaneous choice of unit scalars

For a totally complex number field containing a primitive $n$th root of unity, with $n>0$ and rank $r+1$ with $r>0$, fix a finite set $S_0$ of finite places and one component at each. In `UnitMassStatement`, `unitMass` constructs local central Haar measures with the matching prescriptions `PrescribedMeasures` and the projection and cofinite level conditions `ProjectedMeasures`. In addition it retains `UnitMass` at **every** finite place outside $S_0$. This says that both `kpTraceUnitScale` factors equal one, on the integral subgroup for the linear group and on its full inverse image for the covering group.

This is a refinement of the measure choice in `KPTracePrescribedMeasures`. The local construction `exists_localPrescription` fixes the two central masses at one outside $S_0$. Taking inverse nonnegative real masses gives `UnitMass`. The same choices realize the selected and infinite prescriptions. Removing the infinite places, the selected set and the exceptions to `eventually_adelicTameLinearLevel_eq` gives the cofinite level conditions, using `central_pow_integral` for the positive power $n/\operatorname{kpCenterDegree}(r+1,n,c)$.

The consequence `UnitMass.linear` takes all selected linear multipliers equal to one. Every term of the finite-support product of `kpTraceLinearMultipliers` is then one, so the product equals one.
