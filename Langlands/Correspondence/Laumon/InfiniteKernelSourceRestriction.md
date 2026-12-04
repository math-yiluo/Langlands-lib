# The constant-input kernel on the source affine chart

Let `A × A'` be the affine Fourier plane and `D × D'` the product of the
projective completions. The morphism `infiniteKernelPlaneOpen k` is
`J : A × A' ↪ A × D'`. It is the relative affine-line base change of
`A' ↪ D'`, after identifying `A × A'` with the affine line over `A'`.
Write `c : A × D' ↪ D × D'` for the standard source affine chart.

`fourierKernelCharts_eq_infiniteKernelPlaneOpen_comp` identifies the composite
`A × A' ↪ D × A' ↪ D × D'` with `J ≫ c`. In the relative projective line this is
the commutative square of the standard affine chart under base change along
`A' ↪ D'`.

The isomorphism `infiniteKernelSourceRestrictionIso` identifies `c^* B̄_𝟙`,
where `B̄_𝟙` is the unshifted extended kernel for the constant input, with
`D(J_!) L_ψ(xx')`. Monoidality of pullback identifies pullback of the constant
unit on the source line with the unit of the plane. The unit constraint
reduces the tensor product in the kernel definition to the character sheaf.
Composition of open extensions and the counit for the open chart then give
`c^* (c ∘ J)_! ≅ J_!`.

This comparison relates the extensions in the Fourier kernel of Laumon 1987,
(1.3.1.2) and (2.3.3.1)(i), to the extension over `A × D'` in Katz–Laumon
1985, Théorème (2.4.4).

The common plane immersion `infiniteKernelPlaneOpen` is used with torsion and derived coefficients. [Fourier kernel geometry](KernelAcyclicity.md)
