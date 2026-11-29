# The chambers of a standard Levi space and the Weyl elements realizing them

Module `Langlands.LinearAlgebra.GMFamilyWeylChambers`, namespace `Langlands.GMFamily`.

## Setting

`E` is a finite-dimensional real inner product space, `R ⊆ E` a root set (`IsRootSet`, module
`Langlands.LinearAlgebra.GMFamilies`), `h₀ ∈ E` a point at which no root vanishes (`hh₀`), and
`B = positiveSimpleRoots R h₀` the simple roots of the chamber of `h₀`. A group `W` acts on `E` by
linear isometries, `act : W →* (E ≃ₗᵢ[ℝ] E)`, preserving `R` (`hRW`). Some results also use the
three properties of the Weyl group proved in `Langlands.LinearAlgebra.GMFamilyCoxeterChambers`,
taken here as hypotheses:

- `hKF`: if `x` and `act w x` both lie in the closed chamber `C̄ = chamberClosure R h₀`, then
  `act w x = x`;
- `hdom`: every point has a translate `act w y ∈ C̄`;
- `hD`: `⟪act w H, z⟫ ≤ ⟪H, z⟫` for `H, z ∈ C̄`.

For a set `J ⊆ B` the subspace `a_J = (span ℝ J)ᗮ` is the standard Levi space of `J` (in the
application, `𝔞_J = {H ∈ 𝔞_0 : α(H) = 0, α ∈ J}`). For `b ∈ E`, `b_S` denotes the orthogonal
projection `(span ℝ S)ᗮ.starProjection b` of `b` to `a_S`.

The module describes the chambers `parabolics R a_J` of `a_J`, their simple roots, their walls
and a positive orthogonal set, in terms of the faces of `C̄` (module
`Langlands.LinearAlgebra.GMFamilySimpleRootFaces`) and Weyl elements. This is the Euclidean part
of Arthur's parametrization of the chambers of `𝔞_P` by the Weyl sets `W(𝔞_P, 𝔞_{P_1})`
(J. Arthur, *On a family of distributions obtained from Eisenstein series II: Explicit formulas*,
Amer. J. Math. 104 (1982), §§1–2, pp. 1292–1298, registered as
`arthur-1982-eisenstein-distributions-II`). It also contains the unshifted estimate underlying
Lapid's inequality (15) (E. Lapid, 2011, §7, p. 326, registered as
`lapid-2011-asymptotic-inner-product-truncated-eisenstein`). The points `w⁻¹(H_S)` of this module
are projections of `H` itself, with no affine shift. Arthur's `Y_Q(T)` (1982, p. 1295) is the
projection to `𝔞_M` of `t⁻¹(T − T_0) + T_0`. Lapid's (15) is a lower bound
`⟨α, Y_Q(T)⟩ ≥ c‖T‖` for these affine points, uniform for `T` in a cone `C` as in his Theorem 1.
The module proves the pointwise comparison `⟪b, H⟫ ≤ ⟪w⁻¹(b_S), w⁻¹(H_S)⟫` behind (15), not (15)
itself. The underlying root-system facts are in N. Bourbaki, *Lie groups and Lie algebras,
Chapters 4–6*, Ch. V, §§1, 3 and Ch. VI, §1. The proofs below are direct Lean arguments; they do
not follow a particular text.

## The definition

`IsSimpleRootRealization act w J S` (for sets `J, S ⊆ E`): `act w b ∈ S` for every `b ∈ J`, and
`act w⁻¹ b ∈ J` for every `b ∈ S`. For sets of simple roots this says that `w` maps `J` onto `S`
(the maps are inverse bijections). Arthur 1982, p. 1292, defines `W(𝔞_M, 𝔞_{M_1})` as the
isomorphisms `𝔞_M → 𝔞_{M_1}` obtained by restricting elements of the Weyl group `W_0`; elements
mapping the simple roots of `J` onto those of `S` are the standard representatives of these
restrictions for standard Levi spaces. It is an internal definition of the Library.

## Results and proofs

**Action lemmas.** `act_inv_apply`, `act_inv_apply_apply`, `act_apply_inv_apply`,
`act_mul_apply`, `inner_act_inv_left`, `inner_act_inv_right` are the group-action identities.
`act_mem_rootSet_iff`, `act_mem_posSet_iff` (`act w β ∈ posSet R h ↔ β ∈ posSet R (act w⁻¹ h)`)
and `act_mem_positiveSimpleRoots_iff` transport roots, positive roots and simple roots along
`act w`. `apply_mem_span_of_forall`: an isometry carrying `S₁` into `S₂` carries `span S₁` into
`span S₂`.

**Realizations.** For `w` realizing `J → S`: `apply_mem_span`, `inv_apply_mem_span` (spans),
`apply_mem_orthogonal`, `inv_apply_mem_orthogonal` (`act w` maps `a_J` into `a_S`, `act w⁻¹`
maps `a_S` into `a_J`), and `starProjection_inv_apply`: `act w⁻¹` intertwines the orthogonal
projections, `proj_{a_J}(w⁻¹ e) = w⁻¹(proj_{a_S} e)`. Proof of the last: `w⁻¹(proj_{a_S} e)`
lies in `a_J`, and `w⁻¹ e - w⁻¹(proj_{a_S} e) = w⁻¹(e - proj_{a_S} e)` lies in `span J`, which
characterizes the projection (`eq_starProjection_of_mem_orthogonal`).

**Levi spaces.** `isLeviSpace_orthogonal_span`: for `J ⊆ B`, `a_J` is a Levi space
(`IsLeviSpace`). Proof: take a face point `x` of type `J` (`exists_isSimpleFacePoint`); by the
Library's `leviSpaceOf_eq_orthogonal_span_active`, `leviSpaceOf R x` is the orthogonal of the span
of the simple roots vanishing at `x`, and these are exactly the elements of `J`.

**Chambers.** Let `w` realize `J → S` and let `x` be a face point of type `S`.

- `isRegular_inv_apply`: `act w⁻¹ x` is a regular point of `a_J`. It lies in `a_J` by
  `inv_apply_mem_orthogonal`. If a root `α` vanishes at `act w⁻¹ x`, then `act w α` vanishes at
  `x`, so lies in `span S` (`inner_eq_zero_iff_of_isSimpleFacePoint`), hence `α ∈ span J` and its
  restriction to `a_J` is zero.
- `posSet_inv_apply_eq`: two such points `act w⁻¹ x`, `act w⁻¹ x'` have the same positive roots:
  by `inner_pos_iff_of_isSimpleFacePoint` positivity of `act w β` at a face point of type `S`
  does not depend on the point.
- `eq_of_starProjection_eq`: two simple roots `b, b'` with `b ∉ S` and equal projections to
  `a_S` are equal: `b - b' ∈ span S`, so `b ∈ span (insert b' S)`, and
  `mem_of_mem_span_positiveSimpleRoots` gives `b = b'` or `b ∈ S`.
- `mem_of_mem_positiveSimpleRoots`, `mem_posSet_of_mem_positiveSimpleRoots`,
  `inner_eq_zero_iff_mem_of_isSimpleFacePoint`: small facts on simple roots and face points.
- `exists_realization_of_isRegular` (**every regular point lies in such a chamber**): for a
  regular `h ∈ a_J` there are `w` and `S ⊆ B` with `w` realizing `J → S` and `act w h` a face
  point of type `S`. Proof: perturb `h` to `y = h + t h₀` with `t > 0` small, so that the roots
  nonzero at `h` keep their signs (`exists_pos_perturbation`), and by `hdom` choose `w` with
  `act w y ∈ C̄`. Then `z = act w h ∈ C̄`, and `z` is a face point of type
  `S = {b ∈ B : ⟪b, z⟫ = 0}`. Since `h` is regular, the roots vanishing at `h` are exactly those
  of `span J`; thus `β ∈ span J ↔ act w β ∈ span S` for roots `β`, and `act w` maps the positive
  roots of `span J` to positive roots (on them `y` is `t h₀`). The transport lemma
  `apply_mem_of_mem_span_iff`, applied to `act w` and to `act w⁻¹`, gives `w J ⊆ S` and
  `w⁻¹ S ⊆ J`.
- `realization_unique` (uses `hKF`): if `w : J → S` and `w' : J → S'` with face points `x`, `x'`
  give chambers with the same positive roots, then `S = S'` and `act w⁻¹ = act w'⁻¹` on `a_S`.
  Proof: for every face point `x₁` of type `S`, `act (w' w⁻¹) x₁` lies in `C̄` (a positive root
  negative there would give a root positive on one chamber and negative on the other), so `hKF`
  gives `act w⁻¹ x₁ = act w'⁻¹ x₁`. Two linear maps agreeing on the face agree on `a_S`
  (`eq_of_eq_on_isSimpleFacePoint`). Then `x` and `x'` have the same positive roots, and a simple
  root of `S` vanishes at `x` while a simple root outside `S'` is positive at `x'`, so `S ⊆ S'` and
  symmetrically.
- `mem_simpleRoots_iff` (**simple roots of a chamber**): for `v ∈ a_J`,
  `v ∈ simpleRoots a_J (posSet R (act w⁻¹ x))` iff `v = act w⁻¹ (b_S)` for some `b ∈ B ∖ S`.
  Proof: `act w⁻¹ x` lies in the closed chamber of `act w⁻¹ h₀`, whose simple roots are
  `act w⁻¹ B`, and `a_J = leviSpaceOf R (act w⁻¹ x)` (`leviSpaceOf_eq_of_isRegular`). The
  Library's `simpleRoots_posSet_eq_image` describes the simple roots of the chamber as the
  restrictions to `a_J` of the simple roots of `act w⁻¹ h₀` not vanishing at `act w⁻¹ x`, that is
  of `act w⁻¹ b`, `b ∈ B ∖ S`; and the restriction of `act w⁻¹ b` is `act w⁻¹ (b_S)` by
  `starProjection_inv_apply`. The statement takes the subspace as `a` with `ha : a = a_J`.
- `apply_inv_apply_eq_of_isAdjacentAlong` (uses `hKF`; **the wall is fixed**): let `w : J → S`,
  `x` a face point of type `S`, `x₂ ∈ C̄`, `w₂ ∈ W`, `v = act w⁻¹ (b_S)` with `b ∈ B`, and suppose
  every root whose restriction to `a_J` is not a multiple of `v` has the same sign on
  `act w⁻¹ x` and on `act w₂⁻¹ x₂` (the third clause of `IsAdjacentAlong`). Then
  `act w₂ (act w⁻¹ z) = z` for all `z ∈ (span (insert b S))ᗮ`. Proof: for every face point `q`
  of type `S ∪ {b}`, `act (w₂ w⁻¹) q ∈ C̄`: for a positive root `β`, either the restriction of
  `w₂⁻¹ β` is a multiple of `v`, and then `⟪w₂⁻¹ β, w⁻¹ q⟫ = 0` because `q` is orthogonal to
  `b` and to `S`; or `-w₂⁻¹ β` has the same sign on both chambers, which forces
  `⟪w (w₂⁻¹ β), x⟫ ≥ 0`, and then `⟪w (w₂⁻¹ β), q⟫ ≥ 0` (directly if `w (w₂⁻¹ β)` is positive, and
  because it then lies in `span S` otherwise). So `hKF` gives `act (w₂ w⁻¹) q = q` on the face,
  hence on `(span (insert b S))ᗮ` by `eq_of_eq_on_isSimpleFacePoint`.
- `exists_sub_eq_smul` (uses `hD`): if `w : J → S`, `w₂ : J → S₂`, `b ∈ B ∖ S` and `w₂ w⁻¹`
  fixes `(span (insert b S))ᗮ` pointwise, then for `H ∈ C̄`,
  `act w⁻¹ (H_S) - act w₂⁻¹ (H_{S₂}) = c • act w⁻¹ (b_S)` with `c ≥ 0`. Proof: `w₂ w⁻¹` realizes
  `S → S₂`, so `act w₂⁻¹ (H_{S₂}) = act w⁻¹ (proj_{a_S}(act (w₂ w⁻¹)⁻¹ H))`. The vector
  `H - act (w₂ w⁻¹)⁻¹ H` is orthogonal to the fixed subspace, so it is `c b + s` with `s ∈ span S`;
  its projection to `a_S` is `c b_S`. Pairing with a face point `q` of type `S` and using `hD`
  gives `c ⟪b, q⟫ ≥ 0` with `⟪b, q⟫ > 0`, so `c ≥ 0`.
- `inner_le_inner_inv_apply_starProjection` (**the unshifted estimate underlying Lapid's (15)**,
  Lapid 2011, §7, p. 326): for `S ⊆ B`, `H ∈ C̄`, `b ∈ B ∖ S` and any `w`,
  `⟪b, H⟫ ≤ ⟪act w⁻¹ (b_S), act w⁻¹ (H_S)⟫`. Here `H_S` is the projection of `H` itself, not of
  Arthur's affine point `t⁻¹(T − T_0) + T_0` (1982, p. 1295). The lemma is a direct comparison
  of orthogonal projections. Proof: the right side is `⟪b, H_S⟫`. The vector `H - H_S` lies in
  `span S` and is nonnegative on `S` (as `H ∈ C̄` and `H_S ⊥ S`). Its coordinates in the pairwise
  obtuse simple roots of `S` are therefore nonnegative, so `inner_nonpos_of_mem_span` (Bourbaki,
  Ch. V, §3, no. 5, Lemma 6 (i)) gives `⟪b, H - H_S⟫ ≤ 0`.
- `exists_positiveOrthogonalSet` (uses `hKF`, `hdom`, `hD`): for `H ∈ C̄` there is
  `Y : Finset E → a_J` with `IsPositiveOrthogonalSet R a_J Y`, `‖Y Q‖ ≤ ‖H‖` for all `Q`, and
  `Y (posSet R (act w⁻¹ x)) = act w⁻¹ (H_S)` for every realization `w : J → S` with face point
  `x`. Construction: `Y Q` is `act w⁻¹ (H_S)` for some (chosen) such triple `(w, S, x)` whose
  chamber has positive roots `Q`, and `0` if there is none; by `realization_unique` the value does
  not depend on the choice. Positivity: let the chambers `Q` and `Q'` of `a_J` be adjacent along
  `v`, that is, `IsAdjacentAlong R a_J Q Q' v`: `v` is a simple root of `Q`, `-v` is a simple
  root of `Q'`, and the two chambers have the same sign on every root whose restriction to `a_J`
  is not a multiple of `v`. They come from realizations `w : J → S` (for `Q`) and `w₂ : J → S₂`
  (for `Q'`) by `exists_realization_of_isRegular`. Since `v` is a simple root of `Q`,
  `mem_simpleRoots_iff` for the chamber of `w` gives `v = act w⁻¹ (b_S)` with `b ∈ B ∖ S`. Thus
  `v` is the simple root of `Q` along the shared wall and `-v` is the corresponding simple root
  of `Q'`. The third clause of adjacency lets `apply_inv_apply_eq_of_isAdjacentAlong` show that
  `w₂ w⁻¹` fixes the wall `(span (insert b S))ᗮ` pointwise. Then `exists_sub_eq_smul` gives
  `Y Q - Y Q' = act w⁻¹ (H_S) - act w₂⁻¹ (H_{S₂}) = c v` with `c ≥ 0`, the orientation that
  `IsPositiveOrthogonalSet` requires: the difference starts from the chamber in which `v` (not
  `-v`) is simple. The Lean proof does not use the clause `-v ∈ simpleRoots a_J Q'`. The bound
  holds because `act w⁻¹` is an isometry and orthogonal projection does not increase norms.
