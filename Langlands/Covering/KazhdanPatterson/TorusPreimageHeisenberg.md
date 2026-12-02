# The torus preimage as a group of Heisenberg type

Let a central cocycle on \(\mathrm{GL}_r(F)\) take values in \(\mu_n(F)\)
and assume \(F\) is a nonarchimedean local field with \(n\) nonzero in \(F\).
`isHeisenbergType_leviPreimage_singletons` proves that the preimage \(M\)
of the diagonal torus is of Heisenberg type with coefficient subgroup
the image of \(\mu_n(F)\). That image is finite, cyclic and central.
Every commutator lies in it because the diagonal image is commutative.
Since coefficients are killed by \(n\), `pow_mem_center_of_commutator_mem`
shows that \(n\)-th powers in \(M\) are central.

If all diagonal entries of the projection of \(y\in M\) are \(n\)-th
powers, lift a diagonal matrix of roots to \(M\). Its \(n\)-th power
differs from \(y\) by a central coefficient, so \(y\) is central.
Thus the kernel of the entrywise map to \((F^\times/(F^\times)^n)^r\)
lies in the centre of \(M\). The local-field theorem
`finite_quotient_range_powMonoidHom` gives finiteness of the target and
hence of \(M/Z(M)\).

`isLagrangian_of_isMaximalCommutative` uses the centralizer characterization
of maximal commutative subgroups. A character agreeing on coefficients with
an injective coefficient character is injective on the coefficient image
by `injective_comp_inclusion_range_leviCoefficientInclusion`.
These results verify the inputs to the Heisenberg construction of
Kazhdan and Patterson, *Metaplectic forms* (1984), §0.3, for an arbitrary
central cocycle with the indicated coefficient group.
