# Positive convergence of the local kernel masses

For a full order and a collection of local trace charts,
`FiniteTwistTraceCylinders.hasProd_pos_localKernelOrderMass` proves that
the product of the local kernel order masses over any set of rational
finite places converges to a positive real number.

Each local subgroup is compact and open and contains the identity, so its
Haar mass is finite and positive. Write the reduced degree of the central
simple algebra as $n+1$. The algebra has dimension $(n+1)^2$ over its centre.
By `eventually_measure_localKernelOrderLevel_one` the local mass is the
normalized order of a residue group outside a finite set. The theorem
`eventually_normalizedResidueOrder_eq_kernelEulerVolume` identifies this
order with the product of Euler factors over the fixed field above that
place, again outside a finite set. Restrict to the chosen set of places,
remove the finite set where the masses and Euler factors differ, apply
`hasProd_pos_kernelEulerVolume` to the remaining places, and multiply back
the positive finite product of the removed masses.

`kernelProductScale` takes this product over the complement of the
exceptional set of the trace cylinders. The reference measures already
retain the local masses at the exceptional places. If the twisted and
untwisted masses agree on the complement, the positive product just proved
supplies the scale in `isTamagawaFiniteProduct_smul_kernelHaar`. Thus
`isTamagawaFiniteProduct_kernelProductScale` realizes both full finite
trace products by rescaling their respective reference measures.
