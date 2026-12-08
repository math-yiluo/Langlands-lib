# Chow's theorem for compact submanifolds of projective space from three inputs

Module `Langlands.AlgebraicGeometry.PointManifold.ProjectiveSubmanifoldReduction`,
namespace `Langlands.AlgebraicGeometry.PointManifold`. The module proves that
`ProjectiveSubmanifoldAlgebraicityStatement` (module
`Langlands.AlgebraicGeometry.PointManifold.ProjectiveSubmanifoldStatement`)
follows from the three propositions below.

- `CompactImmersionZariskiClosedStatement` (module
  `Langlands.AlgebraicGeometry.PointManifold.CompactImmersionStatement`): the image
  of an injective holomorphic immersion of a compact complex manifold into the
  complex points of a smooth, separated, quasi-compact scheme over `ℂ` is the set
  of complex points of a Zariski-closed set.
- `ReducedSubmanifoldSmoothStatement` (module
  `Langlands.AlgebraicGeometry.PointManifold.ReducedSubmanifoldStatement`): the
  reduced closed subscheme on such a Zariski-closed set is smooth of relative
  dimension equal to the dimension of the manifold.
- `ClosedImmersionSubmanifoldDiffeomorphStatement` (module
  `Langlands.AlgebraicGeometry.PointManifold.ClosedImmersionSubmanifoldStatement`):
  a compact submanifold whose points are those of a smooth closed subscheme is
  analytically diffeomorphic to the complex manifold of that subscheme,
  compatibly with the inclusions.

## Results

- `quasiCompact_of_specField q`: every morphism `q` from the spectrum of a field
  to a scheme is quasi-compact. The spectrum of a field has a single point, so
  the preimage of every affine open is subsingleton, hence compact
  (`quasiCompact_iff_forall_isAffineOpen`).
- `exists_rationalPoint_lift_iff T C q`: let `T` be a scheme over `Spec ℂ`,
  `C : TopologicalSpace.Closeds T.left`, and
  `ι = (Scheme.IdealSheafData.vanishingIdeal C).subschemeι` the inclusion of the
  reduced induced closed subscheme on `C`, regarded over `Spec ℂ` through
  `ι ≫ T.hom`. A complex point `q` of `T` is `p ≫ Over.homMk ι rfl` for some
  complex point `p` of this subscheme exactly when
  `q.left (IsLocalRing.closedPoint ℂ) ∈ C`. The forward direction holds because
  the range of `ι` is `C` (`ReducedSubscheme.range_subschemeι_vanishingIdeal`).
  For the converse, `Spec ℂ` is reduced and has a single point, and `q.left` is
  quasi-compact by `quasiCompact_of_specField`. Its range lies in `C`, so
  `ReducedSubscheme.exists_lift_vanishingIdeal` factors `q.left` as `l ≫ ι`. The
  morphism `l` lies over `Spec ℂ` because `l ≫ ι ≫ T.hom = q.left ≫ T.hom` is
  the identity.
- `projectiveSubmanifoldAlgebraicity_of_premises hZ hS hA` applies the three
  propositions to an injective holomorphic immersion `φ : M → ℙ^N(ℂ)` of a
  compact complex manifold of dimension `d`. Take
  `T = Over.mk (projectiveSpaceToSpec ℂ N)`. Its
  structure morphism is smooth of relative dimension `N`
  (`ProjectiveSpace.smoothOfRelativeDimension_projectiveSpaceToSpec`), and it is
  proper (`projectiveSpaceToSpec_isProper`, module
  `Langlands.AlgebraicGeometry.ProjectiveSpace.Structure`), hence separated and
  quasi-compact.
  1. `hZ` gives a closed set `C` of `T.left` whose complex points are exactly the
     points of the range of `φ`.
  2. Let `X` be the reduced induced closed subscheme on `C`, as an object
     `Over.mk (ι ≫ T.hom)`. `hS` makes `X.hom` smooth of relative dimension `d`.
  3. `i = Over.homMk ι rfl : X ⟶ T` is a closed immersion, since `ι` is
     Mathlib's closed immersion of an ideal sheaf's subscheme. By
     `exists_rationalPoint_lift_iff`, a complex point of `T` lies in the range
     of `φ` exactly when it factors through `i`.
  4. `hA` gives the analytic diffeomorphism `ψ : M ≃ X(ℂ)` with
     `ψ x ≫ i = φ x`.
  5. `X.hom = ι ≫ projectiveSpaceToSpec ℂ N` is proper as the composite of a
     closed immersion and a proper morphism.

## Provenance

The reduction follows the classical argument for the existence assertion in
Chow's theorem as stated in J. S. Milne, *Introduction to Shimura
Varieties*, Theorem 3.11 (printed p. 291; literature ID
`arthur-ellwood-kottwitz-2005-harmonic-analysis-shimura`): a closed complex
submanifold of `ℙ^N(ℂ)` is the set of complex points of a Zariski-closed set
(J.-P. Serre, *Géométrie algébrique et géométrie analytique*, Ann. Inst.
Fourier 6 (1956), §19, Proposition 13, printed p. 29; literature ID
`serre-1956-gaga`), and the reduced subscheme on that set is smooth with the
given submanifold as its complex manifold (Serre, §5, printed p. 9, and §6,
Propositions 3 and 4, printed pp. 9–10). The Lean proof combines these inputs
using the reduced induced closed subscheme of
`Langlands.AlgebraicGeometry.ReducedSubscheme`.
