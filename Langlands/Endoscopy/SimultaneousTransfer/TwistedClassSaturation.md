# Closed images of saturated sets and twisted saturation along a Borel subgroup

Module `Langlands.Endoscopy.SimultaneousTransfer.TwistedClassSaturation`, namespace
`Langlands.Endoscopy.SimultaneousTransfer.TwistedClassClosed`.

Throughout, `k` is an algebraically closed field and schemes are schemes over `Spec k`
(objects of `Over (Spec k)`). A *rational point* of `X` is a morphism
`Over.mk (𝟙 (Spec k)) ⟶ X`. It is identified with its image `x.left pt` of the closed point
`pt` of `Spec k`. Products are the cartesian products of `Over (Spec k)`.

## `exists_rationalPoint_of_mem_image`

Let `φ : X ⟶ Y` be a morphism of schemes locally of finite type over `k`, and let `A ⊆ X` be
closed. If a rational point `y` of `Y` lies in `φ(A)`, then `y = φ ∘ x` for some rational point
`x` of `X` lying in `A`.

*Proof.* The fibre `A ∩ φ⁻¹(y)` is closed and nonempty. `X` is a Jacobson space because it is
locally of finite type over a field, so this fibre contains a closed point of `X`. Over an
algebraically closed field a closed point is rational (`exists_rationalPoint_of_isClosed`).
Rational points are determined by their image point (`rationalPoint_ext`).

## `isClosed_image_of_saturated`

Let `F : X ⟶ Y` be an open, surjective morphism between quasi-compact, quasi-separated schemes
locally of finite type over `k`. Let `A ⊆ X` be closed and *saturated on rational points*: for
rational points `x, x'` with `F ∘ x = F ∘ x'` and `x ∈ A`, also `x' ∈ A`. Then `F(A)` is closed.

*Proof.* `X` is noetherian, so `A` is constructible. By Chevalley's theorem
(`Scheme.Hom.isConstructible_image`) `F(A)` is constructible, and so is
`D = F⁻¹(F(A)) \ A`. Suppose `D` is nonempty. A nonempty constructible subset of a Jacobson
scheme contains a closed point (`BorelConjugateCover.eq_empty_of_isConstructible_of_inter_closedPoints`),
and that point is a rational point `x`. Since `F(x) ∈ F(A)`, the previous lemma gives a rational
point `z ∈ A` with `F ∘ z = F ∘ x`. Saturation then puts `x` in `A`, a contradiction. Hence
`F⁻¹(F(A)) = A`. By surjectivity, `F(A)ᶜ = F(Aᶜ)`, which is open because `F` is open.

## `twistedTranslate`, `comp_twistedTranslate`

For a group scheme `G` and a morphism `τ : G ⟶ G` of schemes, `twistedTranslate τ` is the
morphism `G × G ⟶ G`, `(g, x) ↦ g⁻¹ x τ(g)`. `comp_twistedTranslate` evaluates it on points.

## `exists_isClosed_twisted_saturation`

Let `G` be a smooth, connected, affine group scheme over `k`, let `i : B ⟶ G` be a Borel subgroup
(`IsBorelSubgroup`), let `τ : G ⟶ G` be an endomorphism, and let `Y ⊆ G` be a closed subset.
Suppose the rational points of `Y` are stable under the twisted action of `B(k)`: for
`b ∈ B(k)` and rational `y ∈ Y`, also `i(b)⁻¹ y τ(i(b)) ∈ Y`. Then there is a closed subset
`Z ⊆ G` whose rational points are exactly the `x ∈ G(k)` with `g⁻¹ x τ(g) ∈ Y` for some
`g ∈ G(k)`.

This is the twisted form of the classical argument that saturating a closed `B`-stable set under
`G` gives a closed set, because `G/B` is complete.

*Proof.* `IsBorelSubgroup.exists_properQuotient_of_solvableProperFixedPoint` applies to the Borel
fixed point theorem `solvableProperFixedPoint`. It gives a morphism `q : G ⟶ Q` with the
following properties:

- `Q` is proper over `k`.
- `q` is smooth, surjective and quasi-compact.
- `q ∘ g = q ∘ h` exactly when `g⁻¹ h` lies in the image of `i`.

Let `Ψ = twistedTranslate τ` and `E = Ψ⁻¹(Y)`, a closed subset of `G × G`. The map
`F = q × id : G × G ⟶ Q × G` is smooth, hence flat and universally open, and it is surjective.

`E` is saturated along `F` on rational points. If `F(g, x) = F(g', x')`, then `x' = x` and
`g' = g i(b)` for some `b ∈ B(k)`. Then `Ψ(g', x) = i(b)⁻¹ Ψ(g, x) τ(i(b))`, which lies in `Y`
by stability. By `isClosed_image_of_saturated`, `F(E)` is closed.

Let `Z` be the image of `E` under the second projection `G × G ⟶ G`. It equals the image of
`F(E)` under the projection `Q × G ⟶ G`, which is a closed map because `Q` is proper, so `Z` is
closed. A rational point `x` lies in `Z` exactly when some `(g, x) ∈ E` (by
`exists_rationalPoint_of_mem_image`), that is, when `g⁻¹ x τ(g) ∈ Y`.
