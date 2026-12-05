# Algebraic dependence along a compact submanifold with Zariski-closed image

The module `Langlands.AlgebraicGeometry.PointManifold.Analytic.ClosedImageDependence` proves
the following. Let `s` be a holomorphic map from a compact complex manifold of dimension `d` to
the complex points of a smooth complex scheme `T`, and suppose its image is exactly the set of
complex points of a closed subset `C` of `T`. Then any `d + 1` regular functions on an affine
open `W` of `T` satisfy a nonzero polynomial relation along `s`. All declarations are in the
namespace `Langlands.AlgebraicGeometry.PointManifold`.

## Main results

```lean
theorem coordValue_sectionsCoordEquiv (W : T.left.Opens) (f : Γ(T.left, W))
    (q : RationalPoint ℂ T) :
    coordValue W (sectionsCoordEquiv W f) q = localValue T W f q

theorem exists_relation_of_isClosed {d : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Fin d → ℂ) M] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω M] [CompactSpace M]
    {s : M → RationalPoint ℂ T}
    (hs : letI := smoothSchemePointCharts hT
      ContMDiff 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin N → ℂ) ω s)
    (C : TopologicalSpace.Closeds T.left)
    (hCs : ∀ q : RationalPoint ℂ T, q.left (IsLocalRing.closedPoint ℂ) ∈ C ↔ q ∈ range s)
    {W : T.left.Opens} (hW : IsAffineOpen W) (b : Fin (d + 1) → Γ(T.left, W)) :
    ∃ Q : MvPolynomial (Fin (d + 1)) ℂ, Q ≠ 0 ∧
      ∀ (x : M) (hx : (s x).left (IsLocalRing.closedPoint ℂ) ∈ W),
        MvPolynomial.eval
          (fun i => Picard.pointEval T (s x) (T.left.presheaf.germ W _ hx (b i))) Q = 0
```

Here `T` is a scheme over `Spec ℂ` with `hT : SmoothOfRelativeDimension N T.hom`, and the
complex points of `T` carry the analytic atlas `smoothSchemePointCharts hT`. The first result
says that the coordinate value of a section transported to the coordinate ring of the open
subscheme `W` is its value as a section.

In the main theorem, `M` is a compact complex analytic manifold of dimension `d` and `s` is
holomorphic. The hypothesis `hCs` says that a complex point of `T` has its closed point in `C`
exactly when it lies in the image of `s`. The conclusion is a nonzero polynomial `Q` that
vanishes at the values `b_0(s x), …, b_d(s x)` for every `x ∈ M` with `s x` over `W`.

This is precisely the dependence hypothesis, with `n = d`, of
`mem_image_of_mem_closure_of_isPreconnected` in the module
`Langlands.AlgebraicGeometry.PointManifold.Analytic.CompactImmersionComponent`, and it holds for
every affine open `W`. Without the closedness hypothesis on the image, this dependence is the
content of Siegel's bound along a compact complex manifold
(`CompactImageAlgebraicDependenceStatement`). The present module does not use that statement:
it derives the dependence from the Zariski-closedness of the image by a dimension count.

## Proof

Let `R` be the set of complex points of the open subscheme `W` whose image in `T` lies in the
image of `s`. Let `B` be the `ℂ`-algebra of functions on `R` obtained by restricting regular
functions on `W`: the image of the evaluation map `Φ` from the coordinate ring of `W` to the
functions `R → ℂ`. Then `B` is of finite type over `ℂ`, hence Noetherian. It is also reduced,
being a subring of a ring of `ℂ`-valued functions.

It suffices to find a nonzero `Q` that kills the images of the `b_i` in `B`: evaluating at the
lift to `R` of a point `s x` over `W` (`exists_rationalPoint_lift`) turns this relation into the
required one, by `localValue_of_mem` and `coordValue_comp`. If `B` is the zero ring, `Q = 1`
works. Otherwise Mathlib's Noether normalization `exists_integral_inj_algHom_of_fg` gives an
injective integral map `g : ℂ[X_1, …, X_r] → B`. Write `z_i = g(X_i)`.

*Surjectivity of the normalizing coordinates on `R`.* Let `v ∈ ℂ^r`. The kernel of evaluation
at `v` is a maximal ideal of the polynomial ring. Because `g` is injective and integral, some
maximal ideal `Q` of `B` lies over it (`Ideal.exists_ideal_over_maximal_of_isIntegral`). The
field `B ⧸ Q` is finite over `ℂ` (`finite_of_finite_type_of_isJacobsonRing`), hence equal to
`ℂ` (`IsSepClosed.algebraMap_bijective`). This gives a `ℂ`-algebra map `χ : B → ℂ` with
`χ(z_i) = v_i`.

Composing `χ` with `Φ` gives a `ℂ`-point `p` of the affine scheme `W`
(`affineSchemePointEquiv`). This point lies in `C`. Otherwise, since `C` is closed and `W` is
affine, some basic open `D(f) ⊆ W` contains `p` and misses `C` (`IsAffineOpen.exists_basicOpen_le`).
Then `f` vanishes at every point of `R`, which lies in `C` by `hCs`, so `Φ(f) = 0`. Hence
`f(p) = χ(Φ(f)) = 0`, contradicting `p ∈ D(f)` (`mem_basicOpen_iff_localValue_ne_zero`). By
`hCs`, the point `p` therefore lies in `R`, and `z_i(p) = v_i`.

*Dimension bound.* Choose regular functions `a_i` on `W` restricting to `z_i`. The map
`x ↦ (a_i(s x))_i` is holomorphic at every point of `s⁻¹(W)`, by `contMDiffAt_coordValue`. By the
surjectivity just shown, it maps `s⁻¹(W)` onto `ℂ^r`. The dimension count `le_of_image_eq_univ`
of `Langlands.Analysis.SeveralComplex.HolomorphicImageDimension` gives `r ≤ d`.

*Dependence.* `B` is reduced, Noetherian and integral over the subalgebra generated by the
`r ≤ d` elements `z_i`. Hence `exists_aeval_eq_zero_of_isIntegral` of
`Langlands.CommutativeAlgebra.IntegralAlgebraicDependence` gives a nonzero relation among any
`d + 1` of its elements.
