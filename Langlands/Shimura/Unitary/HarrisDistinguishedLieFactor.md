# The distinguished derived Lie factor of the Harris group

In the matrix model `HarrisLieAlgebra n I = ℂ × ∏_{i ∈ I} M_n(ℂ)`,
`harrisDistinguishedLie d` includes the trace-zero matrices at the distinguished
place `d`, with the similitude coordinate and all other matrix coordinates zero.
Its inverse image of `harrisKAlgebra n I d` is `specialUnitaryCompactLie n (n - 1)`.
The adjoint action on this ideal is the commutator with the traceless component
of the distinguished matrix coordinate. These formulas are consequences of the
product decomposition of the real group in Kottwitz (1992), p. 655, and the
signature-matrix description in `HarrisArchimedeanPair`.

For every `x` in the Harris Lie algebra, subtracting the embedded traceless
component at `d` leaves a matrix at `d` that is scalar, hence commutes with the
signature matrix. Therefore the distinguished factor surjects onto the quotient
by the complexified Lie algebra of `K_∞`. The argument applies also to the empty
matrix type, where the matrix coordinate is zero.

`harrisRestrictCochain` restricts alternating maps along this inclusion. It
preserves horizontality, Lie algebra equivariance and the Chevalley–Eilenberg
differential by the inverse image calculation and bracket preservation. For a
relative cochain, multilinearity and horizontality let us replace each argument
by its distinguished traceless component one at a time. In particular a relative
cochain with zero restriction vanishes. This is the cochain-level restriction
for the relative complex of Borel–Wallach, I.1.1–1.2.
