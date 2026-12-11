# The trace form is a Casimir form

Module `Langlands.Representation.RealReductive.TraceCasimirFormStatement`, namespace
`Langlands.RealReductive`. It states one proposition and does not prove it.

## Statement

Let `R : RealReductiveGroup 𝔸 G` be a linear real reductive group in a finite-dimensional real
algebra `𝔸`, with Cartan involution `X ↦ X†` (`R.dagger`, a positive involution of `𝔸`), real
Lie algebra `𝔤 = R.lieAlgebra ⊆ 𝔸`, Cartan decomposition `𝔤 = 𝔨₀ ⊕ 𝔭` (`R.realKAlgebra`,
`R.pSpace`) and adjoint action `Ad(g) X = g X g⁻¹`. The form of `†` is

`β(X, Y) = Tr(L_{X Y}) + Tr(L_{Y† X†})`,

`L_a` the left multiplication by `a` on `𝔸` and `Tr` its real trace (the Library's
`involutionInvariantForm R.dagger`, defined in the module
`Langlands.Representation.RealReductive.CasimirElement`).

`TraceCasimirFormStatement R` asserts that there is a Casimir form `B : R.CasimirForm` (module
`Langlands.Representation.RealReductive.CasimirMultiplier`: a symmetric real bilinear form on
`𝔤`, invariant under `Ad(G)`, negative definite on `𝔨₀` and positive definite on `𝔭`) whose form
is `β` restricted to `𝔤`:

`∃ B : R.CasimirForm, ∀ X Y : R.lieAlgebra, B.form X Y = involutionInvariantForm R.dagger X Y`.

Since the fields of a Casimir form are propositions about `B.form`, the statement says exactly
that `β` restricted to `𝔤` satisfies the four conditions.

## Origin

For a linear connected reductive group `G ⊆ GL(n, ℂ)` stable under conjugate transpose, the
reductive data `(G, K, Θ, B)` of Knapp take `B(X, Y) = Re Tr(X Y)`, which is `Ad(G)`-invariant,
negative definite on `𝔨` and positive definite on `𝔭` (A. W. Knapp, *Lie Groups Beyond an
Introduction*, 2nd ed., Birkhäuser, 2002, §VII.2, the examples of reductive groups). The form
`β` is its analogue for a
general finite-dimensional algebra `𝔸` with positive involution `†`: the trace of the matrix `X`
becomes the trace of the left multiplication `L_X`, and the second term makes `β` invariant also
under `†`. On an eigenvector `X† = s X` with `s = ±1`, `β(X, X) = s (Tr(L_{X† X}) +
Tr(L_{X† X}))`, and `Tr(L_{X† X}) > 0` for `X ≠ 0` because `†` is positive; this gives the signs
on `𝔨₀` (`s = −1`) and on `𝔭` (`s = 1`).

The module `Langlands.Representation.RealReductive.CasimirMultiplier` proves
(`CasimirForm.isAdaptedBasis_of_lieTraceForm`) that when a Casimir form `B` has form `β`, the
Library's Casimir element `R.casimir Y s` is the Casimir element `Ω_B` of `B`; this statement
supplies such a `B`.
