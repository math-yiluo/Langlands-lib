# Degree-zero direct-image comparison for closed immersions

Let `i : X ⟶ P` be a morphism of `ℂ`-schemes. Assume that `X` is reduced, that `P` is
locally of finite type over `ℂ`, and that `i.left` is a closed immersion. For a coherent
algebraic module `F` on `X`, `ClosedImmersionModuleDirectImageComparisonStatement` asserts
that `(complexModuleDirectImageComparison i).app F` is an isomorphism. Its source is the
analytification of the algebraic direct image `i_* F`. Its target is the direct image of
the analytification of `F` along the map of complex points. This file states the
assertion and does not prove it.

The source is J.-P. Serre, *Géométrie algébrique et géométrie analytique*, n° 10,
Proposition 11 (printed p. 18, PDF p. 19), for a closed subvariety `Y` of an algebraic
variety `X`. It says that analytification commutes with extension by zero from `Y` to `X`.
Serre's proof compares stalks at a point `x` of `Y`. With `A` the algebraic local ring of
`X` at `x` and `B` the analytic one, the analytic local ring of `Y` at `x` is `B / aB`,
where `a` is the ideal of `Y` in `A` (n° 6, Proposition 4). The stalks of the two sheaves
at `x` are then `E ⊗_{A/a} B/aB` and `E ⊗_A B`, which are isomorphic.

Serre's varieties are reduced. Here the scalar sheaves of `ComplexModuleMorphisms` are the
sheaves of holomorphic functions on complex points, and the statement assumes the source `X`
reduced, so that these are its analytic functions. The target `P` may be non-reduced; its
scalar sheaf is the sheaf of holomorphic functions on `P(ℂ)`.

Together with `ProjectiveSpaceModuleDirectImageComparisonStatement`, this statement implies
`ProjectiveModuleDirectImageComparisonStatement`. That deduction is
`projectiveModuleDirectImageComparison_of_closedImmersion_of_projectiveSpace`.

J.-P. Serre, *Géométrie algébrique et géométrie analytique*, Ann. Inst. Fourier 6 (1956),
1–42. Literature ID `serre-1956-gaga`.
