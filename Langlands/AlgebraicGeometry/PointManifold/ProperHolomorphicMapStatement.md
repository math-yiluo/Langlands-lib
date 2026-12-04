# Holomorphic maps between complex points of smooth proper schemes

Module `Langlands.AlgebraicGeometry.PointManifold.ProperHolomorphicMapStatement`,
namespace `Langlands.AlgebraicGeometry.PointManifold`. The module states the
proposition `ProperHolomorphicMapAlgebraicityStatement` and does not prove it.

## Statement

Let `X` and `Y` be schemes over `Spec ℂ`, written as objects of
`Over (Spec (CommRingCat.of ℂ))`. Suppose that their structure morphisms are
smooth of relative dimensions `n` and `m` (`hX : SmoothOfRelativeDimension n X.hom`,
`hY : SmoothOfRelativeDimension m Y.hom`) and proper (`IsProper X.hom`,
`IsProper Y.hom`). Let `f : RationalPoint ℂ X → RationalPoint ℂ Y` be a map of
complex points, where a complex point is a morphism over `Spec ℂ` from the base
to the scheme. Equip `RationalPoint ℂ X` with the analytic manifold structure
`smoothSchemePointCharts hX`, modelled on `Fin n → ℂ`, and `RationalPoint ℂ Y`
with `smoothSchemePointCharts hY`, modelled on `Fin m → ℂ` (module
`Langlands.AlgebraicGeometry.PointManifold.SmoothSchemePoints`). If `f` is
analytic (`ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin m → ℂ) ω f`), then there is a
morphism `g : X ⟶ Y` over `Spec ℂ` with `p ≫ g = f p` for every complex
point `p` of `X`.

The topology on complex points is `rationalSchemeTopology`, made a local
instance in the module. For complex manifolds, `ContMDiff` of order `ω` is
holomorphy. The proposition therefore says that every holomorphic map
`X^an → Y^an` between the complex manifolds of `X` and `Y` comes from a
morphism of schemes. No uniqueness is stated. When `X` is smooth over `ℂ` it is
reduced, and `g` is determined by its values on complex points (see
`hom_ext_of_smooth` in `Langlands.AbelianScheme.ComplexTorusUniformizationReduction`).

## Relation to the source

J. S. Milne, *Introduction to Shimura Varieties*, in J. Arthur, D. Ellwood and
R. Kottwitz (eds.), *Harmonic Analysis, the Trace Formula, and Shimura
Varieties*, Clay Mathematics Proceedings 4 (2005); literature ID
`arthur-ellwood-kottwitz-2005-harmonic-analysis-shimura`, SHA-256
`88ba9a23fa62e2f62f14af7a5a2a8ffb062be29fc4590bf39c60c173add0a8a7`. Printed
page `p` is PDF page `p + 12`.

- Proposition 3.8 (printed p. 290, PDF p. 302) gives the functor
  `V ↦ V^an` from nonsingular complex varieties to complex manifolds,
  characterized by: (a) `V^an` has the points of `V`, Zariski-open sets are
  open and regular functions are holomorphic; (b) `(𝔸^n)^an = ℂ^n`; (c) étale
  maps become local isomorphisms. Milne's proof builds the structure from étale
  maps to open subvarieties of `𝔸^n`. The atlas `smoothSchemePointCharts` is
  likewise built from étale charts (Conrad's Proposition 5.4). The Library
  proves properties (a) and (c) for it: Zariski-open sets are open
  (`eventually_mem_open`), regular functions are analytic
  (`contMDiffAt_of_pointEval`, both in
  `Langlands.AlgebraicGeometry.PointManifold.SmoothSchemeLocalValues`), and
  étale morphisms of equal relative dimension are local analytic
  diffeomorphisms on points (`isLocalDiffeomorph_rationalSchemePointsMap`).
  The hypothesis on `f` is read as holomorphy of `f : X^an → Y^an`.
- On the same page, Milne observes that not every holomorphic map
  `V^an → W^an` is regular; `z ↦ e^z : ℂ → ℂ` is not. Some compactness
  hypothesis is therefore needed.
- Theorem 3.11 (Chow 1949; printed p. 291, PDF p. 303) states that every
  holomorphic map of projective complex manifolds is regular for their
  algebraic structures. This is the statement above for projective `X` and `Y`.

The proposition assumes properness instead of projectivity. For proper schemes
over `ℂ` the conclusion is part of Grothendieck's GAGA: the analytification
functor is fully faithful on proper `ℂ`-schemes (A. Grothendieck,
*Revêtements étales et groupe fondamental* (SGA 1), Exposé XII, Theorem 4.4 and
its consequences in §4). The projective case is J.-P. Serre, *Géométrie
algébrique et géométrie analytique*, Ann. Inst. Fourier 6 (1956). The graph of
a holomorphic map is a closed analytic subspace of `(X ×_ℂ Y)^an`, so GAGA on
the proper scheme `X ×_ℂ Y` makes it algebraic. These two references are not
among the sources checked for this module.

The module `Langlands.AbelianScheme.ComplexTorusUniformizationReduction`
applies the proposition to a smooth proper scheme `X` uniformized by a
complex torus, with source `X` or `X ×_ℂ X` and target `X`.
