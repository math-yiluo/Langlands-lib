# Rational toral classes along a simply connected derived cover

Module `Langlands.Endoscopy.Weighted.DiagramLieCoverClass` proves the formula for rational
classes in `Langlands.Endoscopy.Weighted.DiagramLieCoverStatement` (module
`Langlands.Endoscopy.Weighted.DiagramLieCover`), under an explicit hypothesis on
geometric points. Declarations are in the namespace
`Langlands.Endoscopy.Weighted.DiagramLieCoverClass`. The Lie vectors `vec` and the
criterion `mem_iff_vec` come from module `Langlands.Endoscopy.Weighted.DiagramLieCoverTorus`.

Let `f : A → G`, Galois pinnings `a` of `A` and `d` of `G`, a cocharacter map `e` and an
index bijection `j` satisfy `IsDiagramLieCover a d f e j`.

- `adjoint_target`: the differential of `f` intertwines `Ad(a')` on `A` with `Ad(f(a'))`
  on `G` (`Lie.targetMap_conjugation`).
- `vec_baseChange`: `vec d (diagramToralPoint (e_K x)) = df(vec a (diagramToralPoint x))`.
  On pure tensors both sides are tangent vectors of cocharacters
  (`DiagramLieCoverTorus.vec_cocharacter`), and they agree because `f` composed with the
  torus of `a` is the torus of `d` composed with `e` (the `torus` field of
  `IsDiagramLieCover`); `DiagramCentersProof.tensor_ext` extends this to all of `K ⊗ Y`.
- `central_eq`: if `IsDiagramCentralLie d y Z`, the base change of `Z` equals
  `vec d (diagramCentralVector d y)`: it is conjugate to it and fixed by conjugation.
- `targetMapLinear_injective_baseChange` (characteristic zero): when `f = p ≫ i` is a
  simply connected derived cover, `df` is injective over `K`. Apply
  `DiagramLieCoverLie.targetMapLinear_injective` to the base change of the cover
  (`IsSimplyConnectedDerivedCover.baseChange_field`) and transport with
  `Lie.kernelBaseChangeLinearEquiv` and `Lie.kernelBaseChangeLinearEquiv_target`.

## The class formula

`class_eq` (with `F` of characteristic zero, `K` an algebraic closure, `A` and `G` locally
of finite type) assumes `hdec`: every `g ∈ G(K)` is `c · f(a')` with `a' ∈ A(K)` and `c` in
the centre subfunctor of `G`. For `IsDiagramCentralLie d y Z` it proves

  `stableToralClass d (diagramLiePoint a d e x y) = {df(V) + Z : V ∈ stableToralClass a (diagramToralPoint x)}`.

First, `vec d (diagramLiePoint a d e x y) = df(U) + Z_K` with
`U = vec a (diagramToralPoint x)` (by `vec_baseChange` and `central_eq`).

- `⊆`. If `Ad(g)(Y_K) = df(U) + Z_K`, write `g = c · f(a')`. The central factor acts
  trivially (`Lie.adjoint_eq_self_of_mem_scheme_center`), and `Ad(f(a'))` fixes `Z_K`,
  so `(Y − Z)_K = df(V')` with `V' = Ad(a'⁻¹)(U)` (`adjoint_target`). For every
  `σ ∈ Aut(K/F)`, `df(σ V') = σ (Y − Z)_K = df(V')`, and injectivity of `df` over `K`
  gives `σ V' = V'`. Galois descent (`Lie.exists_lieKernelMapLinear_eq_of_fixed`)
  produces a rational `V` with `V_K = V'`; `V` is in the class of `x` (conjugate by `a'`),
  and `Y = df(V) + Z` by injectivity of base change
  (`Lie.lieKernelMapLinear_base_injective`), using that `df` commutes with base change
  (`lieKernelMapLinear_targetMapLinear`).
- `⊇`. If `Ad(g)(V_K) = U`, then `Ad(f(g))` carries `(df(V) + Z)_K` to `df(U) + Z_K`.

The hypothesis `hdec` is supplied by
`Langlands.GroupScheme.IsSimplyConnectedDerivedCover.exists_central_mul_lift` (module
`Langlands.Endoscopy.Weighted.DiagramLieCoverLift`) in the final assembly
`Langlands.Endoscopy.Weighted.DiagramLieCoverProof`.
