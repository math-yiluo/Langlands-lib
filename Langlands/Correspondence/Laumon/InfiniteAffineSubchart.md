# The source affine subchart at infinity

In the notation of `Langlands.Correspondence.Laumon.KernelAcyclicity`, let
`X = (D × D') ×_{D'} T_∞'` be the chart at the point `∞'` of the target completion.
The source affine chart `A × D' ↪ D × D'` gives an open immersion
`infiniteAffineChartMap k` of `X₁ = (A × D') ×_{D'} T_∞'` into `X`.
`infiniteAffineProjection k` is the projection `A × D' ⟶ D'`.

The module proves that the maps to `T_∞'` agree under this open immersion and that
the square defining it over `A × D' ↪ D × D'` is Cartesian. The morphism on strict
special fibres has range `infiniteFourierLisseSpecialOpen k ⊤`, the open
`A × s̄_∞'`. The proof `infiniteFourierLisseSpecialOpen_top` applies the range
formula for base changes of open immersions to the successive chart squares
and to the source affine chart over `Spec k`.

These are pullback identities for the subchart used to restrict Laumon's kernel
in Proposition (2.3.3.1)(i), printed p. 161 of *Transformation de Fourier, constantes
d'équations fonctionnelles et conjecture de Weil*, Publ. Math. IHÉS 65 (1987).
