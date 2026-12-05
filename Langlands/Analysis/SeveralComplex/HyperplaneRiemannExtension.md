# Riemann extension across hyperplanes

The module `Langlands.Analysis.SeveralComplex.HyperplaneRiemannExtension` proves the Riemann
extension theorem for bounded holomorphic functions across complex hyperplanes: a function that
is holomorphic on the complement of a hyperplane (or of finitely many coordinate hyperplanes) in
an open set `Ω` of a finite-dimensional complex normed space, and bounded near every point of
`Ω`, extends to a holomorphic function on `Ω`. Holomorphic means `DifferentiableOn ℂ`; by
`Langlands.Analysis.SeveralComplex.analyticOnNhd_of_differentiableOn` this is the same as
complex analyticity on open sets.

These are the cases of a hyperplane and of a union of coordinate hyperplanes of the classical
Riemann extension theorem (Riemann's removable singularity theorem in several complex
variables). It is the analytic input of the extension of finite coverings across a normal
crossings boundary in SGA 1, Exposé XII (arXiv:math/0206203v2), proof of Proposition 5.3
(printed pp. 254–255) and proof of Théorème 5.1, step c) (printed p. 253).

## Main results

- `exists_differentiableOn_prod_extension`: for open `U ⊆ ℂ` and open `V ⊆ E`, a function
  `f : ℂ × E → ℂ` that is holomorphic on `(U \ {0}) × V` and bounded by `B` there agrees on
  `(U \ {0}) × V` with a function `F` that is holomorphic on `U × V` and bounded by `B` on
  `U × V`.
- `exists_differentiableOn_of_locally`: if every point of an open set `Ω` has an open
  neighbourhood `N ⊆ Ω` carrying a holomorphic function that agrees with `f` on `N ∩ D`, for a
  dense set `D`, then one holomorphic function on `Ω` agrees with `f` on `Ω ∩ D`. Openness of
  `Ω` is not assumed separately: it follows from the hypothesis.
- `dense_setOf_ne_zero`: the complement of the kernel of a nonzero continuous linear functional
  `ℓ : E →L[ℂ] ℂ` is dense.
- `exists_differentiableOn_extension_of_ne_zero`: for open `Ω` and a continuous linear functional
  `ℓ`, a function holomorphic on `Ω ∩ {ℓ ≠ 0}` such that every point of `Ω` has a
  neighbourhood on whose points with `ℓ ≠ 0` it is bounded, agrees on `Ω ∩ {ℓ ≠ 0}` with a
  function holomorphic on `Ω`. For `ℓ = 0` the hypothesis is empty and the zero function
  serves.
- `isOpen_setOf_forall_ne_zero`: for a finite set `S` of indices, the points of `ι → ℂ` whose
  coordinates indexed by `S` are all nonzero form an open set.
- `norm_le_of_forall_ne_zero`: a function continuous on an open set `N` and bounded by `B` on
  the points of `N` off the hyperplane `{ℓ = 0}` (with `ℓ ≠ 0`) is bounded by `B` on `N`.
- `exists_differentiableOn_extension_coord`: for a finite index type `ι`, a finite set `S` of
  indices and an open `Ω ⊆ ι → ℂ`, a function holomorphic on the points of `Ω` whose
  coordinates indexed by `S` are nonzero, and bounded near every point of `Ω` on such points,
  agrees there with a function holomorphic on `Ω`.

## Proofs

**Product form.** If `0 ∉ U` there is nothing to extend. Otherwise, for each `w ∈ V` the slice
`z ↦ f (z, w)` is holomorphic and bounded on `U \ {0}`, so by the one-variable removable
singularity theorem (`Complex.differentiableOn_update_limUnder_of_bddAbove`) it becomes
holomorphic on `U` after redefining its value at `0` as its limit there. `F` is this
redefinition, slice by slice. The bound `B` passes to the value at `0` as a limit of values
bounded by `B`. `F` is holomorphic in `z` by construction, and in `w` off `z = 0` because it
equals `f` there. On the slice `z = 0`, the Cauchy integral formula for the holomorphic
function `z ↦ F (z, w)` on a closed disc of radius `r` in `U` gives
`F (0, w) = (2πi)⁻¹ ∮_{|t| = r} t⁻¹ f (t, w) dt`, since `F = f` on the circle. The right side is
holomorphic in `w` by `differentiableOn_circleIntegral_of_continuousOn`: the integrand is jointly
continuous on `V × {|t| = r}` and holomorphic in `w`. So `F` is separately holomorphic and
bounded on `U × V`, and Osgood's lemma `differentiableOn_prod_of_locallyBounded` makes it
holomorphic.

**Gluing.** Two local extensions agree on the overlap of their domains: they are continuous
there and agree on its intersection with `D`, which is dense in the (open) overlap. Choosing a
local extension at each point and evaluating it there therefore defines a function that near
each point coincides with the local extension chosen at that point.

**Density.** A nonzero functional is surjective, hence an open map, and the preimage of the
dense set `{0}ᶜ ⊆ ℂ` under an open continuous map is dense.

**Hyperplane form.** Choose `v` with `ℓ v = 1`. Off the hyperplane, `f` itself is a local
extension. At a point `p` with `ℓ p = 0`, the continuous linear map
`Φ (z, k) = k + (z - ℓ k) • v` satisfies `ℓ (Φ (z, k)) = z`, `Φ (0, p) = p` and
`Φ (ℓ x, x) = x`. For small `δ`, `Φ` maps the product of the disc of radius `δ` about `0` and the
ball of radius `δ` about `p` into a ball about `p` inside `Ω` on whose points off the hyperplane
`f` is bounded, and it maps the points with `z ≠ 0` off the hyperplane. The product form applied
to `f ∘ Φ` gives a holomorphic `G'` on the product, and `x ↦ G' (ℓ x, x)` is a holomorphic
extension of `f` on the open set of `x` with `(ℓ x, x)` in the product, which contains `p`. The
gluing lemma, with `D = {ℓ ≠ 0}` dense, assembles these local extensions.

**Coordinate form.** Induction on `S`. For `S = insert j S'`, apply the hyperplane form, with `ℓ`
the `j`-th coordinate, on the open set `Ω₁` of points of `Ω` whose coordinates indexed by `S'`
are nonzero; this gives `F₁` holomorphic on `Ω₁`. Near each point of `Ω`, `F₁` is bounded by the
bound of `f` on the points of `Ω₁`, by `norm_le_of_forall_ne_zero`: `F₁` is continuous and
equals `f` off the hyperplane `{w j = 0}`. The induction hypothesis applied to `F₁` gives the
extension to `Ω`.
