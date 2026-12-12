# The quotient form of a Casimir form

Let `B` be a `CasimirForm` on the real Lie algebra `𝔤`, with Cartan splitting
`𝔤 = 𝔨 ⊕ 𝔭`. Negative definiteness on `𝔨` makes its intersection with its
`B`-orthogonal complement zero. In finite dimension, the orthogonal-complement
criterion gives a second splitting `𝔤 = 𝔨 ⊕ 𝔨^⊥`. The linear equivalence
`horizontalLift` uses both splittings to identify `𝔭` with `𝔨^⊥` through `𝔤/𝔨`.

For `X ∈ 𝔭`, write `X = S X + L X` using the compact projection `S` and the
orthogonal lift `L`. The quotient form `horizontalForm` on `𝔭` is
`(X, Y) ↦ B(L X, L Y)`. Expanding `B(X, Y)` in the orthogonal splitting gives the
Schur complement formula

\[
B(LX, LY) = B(X,Y) - B(SX,SY).
\]

Thus `B(L X, L X) ≥ B(X, X)`, and `B` is positive definite on `𝔨^⊥`.
The comparison also applies to the two projections of any element of `𝔤`,
since they represent the same quotient class modulo `𝔨`. This comparison
relates bounds in the quotient form to the form on `𝔭` used in `cartanTube`.

The construction is derived from the sign conditions in `CasimirForm`. Lean
uses `LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint` for the orthogonal
splitting and `Submodule.quotientEquivOfIsCompl` for the two quotient
identifications. The Schur complement identity follows from bilinearity and
the vanishing of the mixed terms in the orthogonal splitting.
