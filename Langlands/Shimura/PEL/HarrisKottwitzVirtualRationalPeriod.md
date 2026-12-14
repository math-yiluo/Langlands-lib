# The period equation on the rational Dieudonné lattice

`VirtualDieudonne.FiniteSource` collects the finite Dieudonné realization
over one perfect field, together with its Frobenius, duality and cotangent
comparisons and the affine comparison for the cotangent space. The finite
Dieudonné statement supplies such data. The construction `data` uses the
integral inverse limit of this realization and its induced duality and
cotangent comparisons to obtain a virtual Dieudonné realization.

`FiniteSource.period` expresses the equality of lattice images under the
iterated rational Frobenius and the rational pullback of virtual Frobenius.
For any integral basis the Witt span of the base changed basis is the
image of `x ↦ 1 ⊗ x`. Rational Frobenius on this image acts by the integral
Frobenius on `x`. The rational tower functor on a prime-local map agrees
with rationalization of the integral tower functor, so the pullback is
scalar extension of `virtualPull`. The equality now follows from
`virtualPull_range` on the integral modules.
