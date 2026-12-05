# Étaleness of an algebraization of the bounded holomorphic algebra

Let `j : X ⟶ R` be an open immersion over `ℂ` and let `π : T ⟶ X(ℂ)` be
a surjective covering with finite fibres. The map of complex points of
`j` is injective, so `boundedCoveringAmbientFibreEquiv` identifies the
fibre of the composite at `j(x)` with the fibre of `π` at `x`.

Suppose `X` is locally of finite type and `q : Y ⟶ X` is finite flat with
a `FiniteGAGAComparison` for the bounded holomorphic algebra of `π`.
The theorem `etale_of_boundedCoveringGAGAComparison` proves that `q` is
étale. On each affine open, a complex character of the algebraic section
ring is evaluation at a unique complex point. The comparison identifies
the algebraic fibre there with the analytic fibre. Evaluation on the
covering fibre identifies the latter with the algebra of complex
functions on a finite set. Every rational fibre is therefore split, and
the finite flat étaleness criterion applies.

The proof uses the split rational fibre criterion in `EtaleClosedFibres`,
the evaluation bijection in `ComplexSectionPoints`, and the fibre
calculation in `BoundedCoveringFibres`.
