# The identity tangent kernel of the first abelian \(p\)-divisible level

`Langlands.AbelianScheme.pDivisibleGroupLevelOneLieKernelEquiv` identifies
the identity tangent kernel of \(A[p]\) with that of \(A\) over a field
of characteristic \(p\). Here an identity tangent point is a point over
the dual numbers reducing to the identity.

The proof uses the description of dual-number points at the identity
by derivations of the identity stalk. Multiplication of these points
corresponds to addition of derivations. The characteristic kills the
derivation module, so every identity tangent point of \(A\) factors
uniquely through the kernel of multiplication by \(p\). Its lift still
reduces to the identity by cancellation of the kernel inclusion.
The same argument gives `GroupScheme.torsionLieKernelEquiv` for any
commutative group scheme over the field.

This is the tangent-kernel comparison underlying the use of
first-level Hodge data for the \(p\)-divisible group. See Tian,
*p-Adic Monodromy of the Universal Deformation of a HW-Cyclic
Barsotti-Tate Group*, §3.1, pp. 408–409.
[Published article](https://emis.de/ft/10205)
