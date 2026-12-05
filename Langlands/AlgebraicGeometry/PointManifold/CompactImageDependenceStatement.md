# Algebraic dependence of regular functions along a compact complex manifold

Module `Langlands.AlgebraicGeometry.PointManifold.CompactImageDependenceStatement`,
namespace `Langlands.AlgebraicGeometry.PointManifold`. The module states the
proposition `CompactImageAlgebraicDependenceStatement` and does not prove it. It
imports `Langlands.AlgebraicGeometry.PointManifold.SmoothSchemeLocalValues`, which
provides the analytic atlas `smoothSchemePointCharts` (through
`Langlands.AlgebraicGeometry.PointManifold.SmoothSchemePoints`) and the stalk
evaluation `Picard.pointEval` (from
`Langlands.AlgebraicGeometry.Picard.TangentSpaceStalkDerivation`).

## Statement

Let `T` be a scheme over `Spec ℂ`, written as an object of
`Over (Spec (CommRingCat.of ℂ))`. Suppose that its structure morphism is smooth of
relative dimension `N` (`hT : SmoothOfRelativeDimension N T.hom`), separated
(`IsSeparated T.hom`) and quasi-compact (`QuasiCompact T.hom`). Equip the complex
points `RationalPoint ℂ T` with the topology `rationalSchemeTopology` (a local
instance in the module) and the analytic manifold structure
`smoothSchemePointCharts hT`, modelled on `Fin N → ℂ`.

Let `M : Type` be a compact Hausdorff analytic manifold modelled on `Fin n → ℂ`
(`T2Space M`, `ChartedSpace (Fin n → ℂ) M`, `IsManifold 𝓘(ℂ, Fin n → ℂ) ω M`,
`CompactSpace M`), and let `s : M → RationalPoint ℂ T` be analytic
(`ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin N → ℂ) ω s`). Let `W` be an affine open
subset of `T.left` (`IsAffineOpen W`) and `b : Fin (n + 1) → Γ(T.left, W)` a family
of `n + 1` sections on `W`. Then there is a nonzero polynomial
`P : MvPolynomial (Fin (n + 1)) ℂ` such that, for every `x : M` with
`hx : (s x).left (IsLocalRing.closedPoint ℂ) ∈ W`,

`MvPolynomial.eval (fun i => Picard.pointEval T (s x) (T.left.presheaf.germ W _ hx (b i))) P = 0`.

Here `Picard.pointEval T (s x)` evaluates a germ at the complex point `s x`, with
values in `ℂ`. So `Picard.pointEval T (s x) (T.left.presheaf.germ W _ hx (b i))`
is the value `b i (s x)` of the regular function `b i` at the point `s x`. The
statement says that the `n + 1` holomorphic functions `x ↦ b i (s x)`, defined on
the open set `s⁻¹(W^an)` of `M`, satisfy one nonzero polynomial relation over
`ℂ`. No injectivity or immersion hypothesis is made on `s`. If no point of `M` is
mapped into `W`, the statement holds trivially.

Mathlib's `IsManifold` does not include the Hausdorff property, so the binder
`[T2Space M]` is stated separately. With it, `M` is a compact complex manifold in
the usual sense, the setting of Siegel's theorem below. When `s` is injective, as
for the immersions of the companion statement
`CompactImmersionZariskiClosedStatement`, `M` is automatically Hausdorff: `s` is
continuous, and the topology on the complex points of the separated scheme `T` is
Hausdorff.

## Relation to the sources

- C. L. Siegel, *Meromorphe Funktionen auf kompakten analytischen
  Mannigfaltigkeiten* (Nachr. Akad. Wiss. Göttingen, 1955), proves that the
  meromorphic functions on a connected compact complex manifold of dimension `n`
  form a field of transcendence degree at most `n` over `ℂ` (§1, Theorem 1). The
  proposition above is the form of Siegel's theorem used for algebraicity results,
  as follows. Since `T` is smooth,
  its local rings are factorial. On each connected component `M₀` of `M` whose
  image meets `W`, a regular function on `W` is locally a quotient `g / h` of
  regular functions on `T` whose denominators `h` do not vanish identically along
  `s(M₀)`. So the functions `b i ∘ s` extend to meromorphic functions on `M₀`, and
  Siegel's theorem gives a polynomial relation on `M₀`. A component whose image
  misses `W` imposes no condition. Since `M` has finitely many components, the
  product of these relations is a single nonzero polynomial `P` for all of `M`.
- J. S. Milne, *Introduction to Shimura Varieties*, in J. Arthur, D. Ellwood and
  R. Kottwitz (eds.), *Harmonic Analysis, the Trace Formula, and Shimura
  Varieties*, Clay Mathematics Proceedings 4 (2005) (literature ID
  `arthur-ellwood-kottwitz-2005-harmonic-analysis-shimura`, SHA-256
  `88ba9a23fa62e2f62f14af7a5a2a8ffb062be29fc4590bf39c60c173add0a8a7`; printed
  page `p` is PDF page `p + 12`). Condition 3.10(b) (printed p. 291) says that the
  field of meromorphic functions on a compact complex manifold coming from an
  algebraic variety has transcendence degree equal to its dimension. Theorem 3.11
  (Chow) on the same page is the algebraicity statement that such dependence
  bounds serve.
- J.-P. Serre, *Géométrie algébrique et géométrie analytique*, Ann. Inst. Fourier
  6 (1956) (literature ID `serre-1956-gaga`, SHA-256
  `9898f985dd6932496e26450bfe0beca8655a937032f545b97cebd88d1bc8eb98`), §19,
  Proposition 14 (printed p. 29, PDF p. 30): compact analytic subsets of an
  algebraic variety are algebraic. Serre proves it with Chow's lemma. The
  proposition above gives the dimension count for a proof without Chow's lemma.
  Let `Z` be the Zariski closure in `W` of the points `s x` lying in `W`. If `Z`
  had dimension at least `n + 1`, its coordinate ring would contain `n + 1`
  algebraically independent elements. Lifting them to sections `b i` on `W`, a
  polynomial `P` as above vanishes on `Z`, so `P` is a relation among them and
  `P = 0`. Hence `Z` has dimension at most `n`.

The Library module `Langlands.Analysis.SeveralComplex.ProjectiveRatioDimension`
proves the corresponding count for maps into projective space given by ratio
coordinates (`ProjectiveRatioSystem.exists_kernel_le_vanishing`). The proposition
above has no projective embedding and uses regular functions on an affine open
instead.
