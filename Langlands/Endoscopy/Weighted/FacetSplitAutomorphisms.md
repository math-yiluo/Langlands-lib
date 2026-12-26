# Automorphisms of the geometric group of split coordinates

The module `Langlands.Endoscopy.Weighted.FacetSplitAutomorphisms` collects the computations
with automorphisms of a base-changed group scheme that are needed to build geometric
gradings in split coordinates. For a group scheme `G` over a field `k` and a field
extension `K` of `k`, an endomorphism `α` of the base change `G_K` acts on the points of `G`
with coefficients in any `K`-algebra. The module shows that this action is functorial,
that inner automorphisms act by conjugation on points and by the adjoint action on the Lie
algebra, and that the Galois conjugate of `α` by `σ ∈ Aut_k(K)` acts on `K`-points as
`x ↦ σ(α(σ⁻¹ x))`, and likewise on points with coefficients in the dual numbers `K[ε]`
(on these points `σ` and `σ⁻¹` act invertibly). For split coordinates `S : SplitChart R k`
(module `Langlands.Endoscopy.Weighted.FacetSplitChart`) it adds the Galois action on the
geometric points of the pinned split torus and on the graded coordinates `Residues R k`.

The mathematics is the standard description of the Galois action on morphisms of varieties
defined over `k`: if `X` and `Y` are defined over `k` and `φ : X_K → Y_K` is a morphism, then
`σ` acts by `σφ = σ ∘ φ ∘ σ⁻¹`, where `σ` acts on `K`-points coordinatewise (Springer,
*Linear algebraic groups*, 2nd ed., chapter 11; Serre, *Galois cohomology*, chapter III, §1).
Here the conjugate is built scheme-theoretically, as the base change of `α` along `Spec σ`,
and the formula `σ ∘ α ∘ σ⁻¹` on geometric points and on the geometric Lie algebra is
proved from that definition. The adjoint action
of an inner automorphism is Springer, chapter 4.

Throughout, `kbar = AlgebraicClosure k` and `G_kbar` is the base change of a group scheme
`G` along `Spec kbar → Spec k`. Points of `G` with coefficients in a `k`-algebra `A` are
`Lie.AffinePoints G A`; a `k`-algebra map `f : A → A'` acts on them by `Lie.affineMap G f`.
The equivalence `Lie.affineBaseChangeEquiv k K G A` identifies the `A`-points of `G_K` with
the `A`-points of `G`.

## Descent along an automorphism of the base

Section `Descent`, namespace `Facet.GeometricAut`. For a base change `b : S → B`, an
endomorphism `a` of `S` over `B` (that is, `a ≫ b = b`) and a group scheme `G` over `B`; no
invertibility of `a` is assumed:

- `fstB`, `sndB`, `fstA`, `sndA`: the projections of `b^* G` and of `a^* b^* G`;
  `descHom` and `descInv` are the canonical identification `a^* b^* G ≅ b^* G` on
  underlying schemes and its inverse (`descInv_descHom`, `descHom_fstB`, `descInv_sndA`).
- `baseChange_hom_ext`: a morphism into `b^* G` is determined by its two projections.
- `transportHom b a ha G α`: the base change of an endomorphism `α` of `b^* G` along `a`,
  read on `b^* G` through the descent identification.
- `twistMap b a ha G`: the scheme endomorphism of `b^* G` covering `a` that fixes the
  projection to `G` (`twistMap_fst`) and moves the projection to `S` by `a` (`twistMap_snd`),
  that is `(g, s) ↦ (g, a(s))`. It is an automorphism when `a` is, as for `a = Spec σ`
  below; for a non-invertible `a` it need not be.
- `transportHom_left_fst`: on underlying schemes, the transport of `α` followed by the
  projection to `G` is the twist, then `α`, then the projection to `G`.

## Action on points and Galois conjugation

Namespace `Facet.GeometricAut`, for a field extension `K` of `k` and a group scheme `G`
over `k`:

- `points G α A x`: the action of an endomorphism `α` of `G_K` on `x : Lie.AffinePoints G A`
  for a `K`-algebra `A`; the point is moved to `G_K`, composed with `α`, and moved back.
  `points_comp`, `points_id` and `points_apply` give functoriality and the unfolding.
- `galoisConj G σ α`, for `σ : K ≃ₐ[k] K`: the transport of `α` along `Spec σ`
  (`galoisBaseMap k K σ`, module `Langlands.GroupScheme.Torus.LatticeGalois`).
  `galoisConjAut G σ α` is the same construction for automorphisms, conjugating the base
  change of `α` along `Spec σ` by the descent isomorphism `descentBaseChangeIso`
  (module `Langlands.GroupScheme.CocharacterTransport`); `galoisConjAut_hom` says that its
  underlying morphism is `galoisConj G σ α`.
- `points_galoisConj`: for a `k`-algebra map `f : A → A'` that is `σ⁻¹`-semilinear over `K`,
  that is `f (c • 1) = σ⁻¹(c) • 1` for `c : K`,

  `points G α A' (f x) = f (points G (galoisConj G σ α) A x)`.

  With `F = Lie.affineMap G f` the induced map on points, this is the intertwining identity
  `α ∘ F = F ∘ (conjugate)`, valid for every such `f`. When `F` is bijective, the conjugate
  therefore acts by `F⁻¹ ∘ α ∘ F`; on `K`-points with `f = σ⁻¹`, whose point map is inverse
  to that of `σ`, this is `σ ∘ α ∘ σ⁻¹`. In general `F` need not be injective (for
  instance for evaluation at `0` from `K[t]` to `K` on the additive group), and then only the
  intertwining identity holds. The proof writes `x` and `f x` as the images of points `y` of
  `G_K` over `A` and `y'` over `A'` under `Lie.affineBaseChangeEquiv`, and shows that
  `specMap f` (the spectrum map of `f`), then `y`, then `twistMap` is `y'`, by comparing
  projections (`baseChange_hom_ext`). On the projection to `G`, `twistMap_fst` and
  `affineMap_affineBaseChangeEquiv_left` identify both sides with `specMap f` followed by
  `y` and the projection to `G`. On the projection to the base, `twistMap_snd` and the
  structure maps of `y` and `y'` reduce the claim to `algSpec_hom_specMap`, which is where
  the semilinearity of `f` enters: the structure map of `Spec A'` is `specMap f`, then the
  structure map of `Spec A`, then `Spec σ`. `transportHom_left_fst` then finishes.
- `points_galoisConj_of_inverse`: the conjugation formula through a coefficient map `g` on a
  single algebra `A`, under the additional hypotheses that `g` has an inverse `f` on points
  (`hfg` and `hgf`, stated pointwise) and that `f` is `σ⁻¹`-semilinear:
  `points G (galoisConj G σ α) A (g x) = g (points G α A x)`. It is `points_galoisConj` for
  `f` at the point `g x`, followed by `hfg` and `hgf`; both inverse identities are used.
  `affineMap_affineMap_of_leftInverse` supplies such pointwise inverse hypotheses from
  `f ∘ g = id` on coefficients.
- `dualMap τ`: the coefficientwise action of `τ : K ≃ₐ[k] K` on the dual numbers `K[ε]`,
  through which Galois elements act on the Lie algebra.
- `twistedTestMap σ f hf`: a `σ⁻¹`-semilinear `k`-algebra map `f : A → A'` read as a
  `K`-algebra map out of the test algebra `Lie.GaloisTestAlgebra σ A` (the algebra `A` with
  `K` acting through `σ`). `affineMap_galoisTestPoint`: mapping the twisted test point
  `Lie.galoisTestPoint k K σ A G y` along it gives `f` applied to the point of `G` underlying
  `y`, read back on `G_K`. These two are used only for the torus below
  (`characterValue_torusGalois`).

The theorem `eq_of_characterValue_eq` says that the points of a split torus `T` over `K`
with coefficients in a `K`-algebra are determined by the values of all characters of `T`.
It transports the question along an isomorphism of `T` with a standard split torus, whose
points are tuples of units.

## Split coordinates

Namespace `Facet.SplitChart`, for `S : SplitChart R k`. The actions `S.autPoints α` and
`S.autLie α` of an automorphism `α` of `G_kbar` on geometric points and on the geometric Lie
kernel `lieKernel S.G kbar` are the definitions of the module
`Langlands.Endoscopy.Weighted.FacetGeometricGrading`.

- `autPoints_eq` and `autLie_val` unfold them to `GeometricAut.points` with coefficients
  `kbar` and `kbar[ε]`.
- `autPoints_mul`, `autPoints_one`, `autPoints_pow`, `autLie_mul`, `autLie_one`,
  `autLie_pow`: both are monoid actions, and `α ^ n` acts by the `n`-th iterate.
- `innerAut g`: the inner automorphism of `G_kbar` given by a geometric point `g`.
  `autPoints_innerAut`: it acts on points by `x ↦ g x g⁻¹`. `autLie_innerAut`: it acts on
  the Lie kernel by the adjoint action `adjoint S.G kbar g` (module
  `Langlands.GroupScheme.Lie.InnerAdjoint`).
- `autPoints_galoisConjAut`: for `σ : Gal(kbar/k)`,
  `S.autPoints (galoisConjAut S.G σ α) (σ • x) = σ • S.autPoints α x`. It is
  `points_galoisConj` with `f = σ⁻¹`, through `points_galoisConj_symm` and
  `points_galoisConj_smul`; `affineMap_symm_affineMap` and `affineMap_affineMap_symm` say
  that `σ` and `σ⁻¹` are inverse on geometric points, `smul_points_eq` that `σ • x` is the
  base-change map of `σ`, and `galoisSymm_algebraMap` gives the semilinearity hypothesis.
- `autLie_galoisConjAut`: the same identity on the Lie kernel,
  `S.autLie (galoisConjAut S.G σ α) (σ • X) = σ • S.autLie α X`. By `smul_lieKernel_val`,
  `σ` acts on the dual-number points underlying `X` by `dualMap σ`; the identity is
  `points_galoisConj_of_inverse` with `g = dualMap σ` and `f = dualMap σ⁻¹`.
- `torusGalois σ h`: the Galois action on a geometric point `h` of the pinned split torus,
  through the torus over `k`. `smul_point`: the embedding `S.point` of torus points into
  geometric points is Galois equivariant. `torusGalois_torusGalois_inv`: `σ` undoes `σ⁻¹`.
- `galoisRepresentation_eq`: the Galois action on characters of the pinned torus is trivial,
  by the field `split` of the split chart. `characterValue_torusGalois`: hence
  `χ(σ h) = σ(χ(h))` for every character `χ`. Its proof starts from
  `Lie.characterValue_galoisRepresentation` for `σ⁻¹` (module
  `Langlands.GroupScheme.Lie.WeightSupportGalois`), which computes the value of the
  `σ⁻¹`-conjugate character at `h` as the value of `χ` at the twisted test point
  `Lie.galoisTestPoint k kbar σ⁻¹ kbar _ h`; the conjugate character is `χ` itself by
  `galoisRepresentation_eq`. Then `affineMap_galoisTestPoint`, for the automorphism `σ⁻¹`
  and the coefficient map `f = σ` (whose hypothesis `f (c • 1) = (σ⁻¹)⁻¹(c) • 1` holds by
  definition), identifies
  `torusGalois σ h` with the image of that twisted test point under `twistedTestMap`, and
  `CoordinateWeights.characterValue_affineMap` moves the coefficient map `σ` out of the
  character value. `torus_ext`: torus points with equal values
  of all characters `S.L.weight χ`, `χ : D.X`, are equal (from `eq_of_characterValue_eq`).
- `galoisResidues σ z`: the coordinatewise action of `σ` on graded coordinates
  `z = (X, c) : Residues R k`, with `galoisResidues_inv`.
- `expand_eq_add_sum`: `S.expand z = S.expand (X, 0) + ∑ a, c a • S.root a`.
  `smul_expand`: for rational split coordinates (`S.Rational`), the Galois action commutes
  with the expansion, `σ • S.expand z = S.expand (galoisResidues σ z)`; the toral part uses
  the field `tangent` and each root vector the field `root` of `SplitChart.Rational`, with
  the `σ`-semilinearity of the Galois action on the Lie algebra.
