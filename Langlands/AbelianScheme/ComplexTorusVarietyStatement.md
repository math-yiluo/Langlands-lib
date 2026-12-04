# Smooth proper complex schemes uniformized by a polarized complex torus

Module `Langlands.AbelianScheme.ComplexTorusVarietyStatement`, namespace
`Langlands.AbelianScheme`. The module defines the structure
`ComplexTorusUniformization` and states the proposition
`ComplexTorusVarietyStatement`, which it does not prove.

## The structure `ComplexTorusUniformization`

Let `X` be a scheme over `ComplexBase = Spec ℂ` whose structure morphism is
smooth of relative dimension `d` (`hX : SmoothOfRelativeDimension d X.hom`), and
let `Λ` be a `ℤ`-submodule of `Fin d → ℂ`. Give the complex points
`RationalPoint ℂ X` the analytic manifold structure `smoothSchemePointCharts hX`
(module `Langlands.AlgebraicGeometry.PointManifold.SmoothSchemePoints`), with
underlying topology `rationalSchemeTopology`. An element
`u : ComplexTorusUniformization X hX Λ` consists of

- a map `u.toFun : (Fin d → ℂ) → RationalPoint ℂ X`;
- `u.isLocalDiffeomorph`: `u.toFun` is an analytic local diffeomorphism
  (`IsLocalDiffeomorph 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) ω`);
- `u.surjective`: every complex point of `X` is a value of `u.toFun`;
- `u.eq_iff x y`: `u.toFun x = u.toFun y` exactly when `x - y ∈ Λ`.

So `u.toFun` induces a bijection `ℂ^d / Λ → X(ℂ)` that is locally biholomorphic.
When `Λ` is a lattice, this is a biholomorphism from the complex torus `ℂ^d / Λ`
onto the complex manifold of `X`. The structure records no group law on `X`.

## Statement

`ComplexTorusVarietyStatement` says the following. Let `d` be a natural number and
`Λ` a `ℤ`-submodule of `Fin d → ℂ` that is discrete (`DiscreteTopology Λ`) and a
full lattice (`IsZLattice ℝ Λ`). If `Λ` has an integral Riemann form
(`ComplexRiemannForm Λ`, module `Langlands.AbelianScheme.ComplexRiemannStatement`),
then there exist a scheme `X` over `Spec ℂ` and
`hX : SmoothOfRelativeDimension d X.hom` with `IsProper X.hom` and a
`ComplexTorusUniformization X hX Λ`.

The hypotheses are those of `ComplexTorusUniformizationStatement`. The
conclusion gives a smooth proper scheme whose complex manifold is the torus.
It does not give a group scheme.

## Relation to the source

J. S. Milne, *Introduction to Shimura Varieties*, in J. Arthur, D. Ellwood and
R. Kottwitz (eds.), *Harmonic Analysis, the Trace Formula, and Shimura
Varieties*, Clay Mathematics Proceedings 4 (2005); literature ID
`arthur-ellwood-kottwitz-2005-harmonic-analysis-shimura`, SHA-256
`88ba9a23fa62e2f62f14af7a5a2a8ffb062be29fc4590bf39c60c173add0a8a7`. Printed
page `p` is PDF page `p + 12`.

- Printed p. 319 (PDF p. 331): a Riemann form for `M = ℂ^n/Λ` is an alternating
  form `ψ : Λ × Λ → ℤ` with `ψ_ℝ(Ju, Jv) = ψ_ℝ(u, v)` and `ψ_ℝ(u, Ju) > 0` for
  `u ≠ 0`. This is the convention of `ComplexRiemannForm`. Theorem 6.7 on the
  same page states that `ℂ^n/Λ` is projective if and only if it is polarizable,
  that is, has a Riemann form. For the proof Milne refers to D. Mumford,
  *Abelian Varieties* (1970), Chapter I.
- Theorem 3.11 (Chow 1949; printed p. 291, PDF p. 303): every projective complex
  manifold has a unique structure of a nonsingular projective algebraic variety.
  Milne concludes after Theorem 6.7 that a polarizable complex torus is a
  projective algebraic variety.
- Proposition 3.8 (printed p. 290, PDF p. 302): the complex manifold `V^an` of a
  nonsingular complex variety `V` is characterized by (a) `V^an` has the points
  of `V`, Zariski-open sets are open and regular functions are holomorphic;
  (b) `(𝔸^n)^an = ℂ^n`; (c) étale maps become local isomorphisms.

Together: `M = ℂ^d/Λ` is `V^an` for a nonsingular projective variety `V` of
dimension `d`. Take `X` to be `V` as a scheme over `Spec ℂ`. It is smooth of
relative dimension `d` and proper. The map `u.toFun` is the composite of the
quotient map `ℂ^d → M`, a surjective local biholomorphism whose fibres are the
cosets of `Λ`, with the identification of `M` with the complex points of `X`.
For this map to be analytic for `smoothSchemePointCharts`, that atlas must
define the manifold `V^an`. It is built from étale charts and has properties
(a) and (c) of Proposition 3.8; see
`Langlands/AlgebraicGeometry/PointManifold/ProperHolomorphicMapStatement.md`.
For `d = 0` the lattice is `0` and `X = Spec ℂ`.
