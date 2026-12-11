# The compact-picture action of the Levi kernel

`ParabolicPair.exists_pos_map_and_integral_inducedLeviKernel` gives the
integrated orbit of a smooth normalized induced vector on the compact
subgroup. Its scalar is the one in the forward Haar formula for the
chosen product measure on the Levi slice.

The vectorwise integral in `InducedCompactPictureAction` first integrates
over the Levi slice and nilradical. The measure-preserving Levi
coordinates write the Levi element as \(m\exp H\). On that element
times \(n\), the inducing action is
\(e^{(\nu+\rho)(H)}\delta(m)\), by uniqueness of the Levi and split
coordinates. The common compact support of the scalar coefficient gives
Bochner integrability after acting on a fixed vector. Fubini integrates
the split and nilradical coordinates with this vector fixed. The resulting
integral over the zero Levi subgroup is evaluation of `inducedLeviKernel`.

`ParabolicPair.inducedLeviKernelOperator` acts on the full \(L^2(K)\) space
with values in the inducing Hilbert space. It uses `continuousOperatorKernel`
to take the \(L^2\) class of the continuous profile obtained by integrating
each kernel row. Its construction uses measures finite on compact sets.
