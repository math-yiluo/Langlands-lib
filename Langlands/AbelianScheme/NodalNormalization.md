# Normalizations of nodal curves

Module `Langlands.AbelianScheme.NodalNormalization`, namespace
`Langlands.AbelianScheme`. The module defines the structure
`NodalNormalization p`: a presentation of a curve `p : X ⟶ Spec k` over a
field `k` as obtained from finitely many smooth proper geometrically connected
curves by glueing finitely many pairs of rational points, each pair to one
node. It contains no theorem.

## The structure `NodalNormalization p`

For a field `k` and a morphism of schemes `p : X ⟶ Spec k`, a term
`D : NodalNormalization p` consists of the following data and conditions.

- The components. A natural number `numComponents`, schemes
  `C i` indexed by `i : Fin numComponents`, morphisms `c i : C i ⟶ Spec k`
  with `IsSmoothProperCurve (c i)` (`Langlands/AbelianScheme/CurveAlbanese.lean`:
  smooth of relative dimension one, proper and geometrically connected), and
  morphisms `ν i : C i ⟶ X` with `ν i ≫ p = c i` (`ν_comp`) that are finite
  (`isFinite`).
- The nodes. A natural number `numNodes`, and for each node
  `e : Fin numNodes` and each `b : Bool` a component index `branch b e` and a
  `k`-rational point `point b e : Spec k ⟶ C (branch b e)`, a section of
  `c (branch b e)` (`point_comp`). These are the two branch points over the
  node `e`.
- `glue`: the two branch points over a node have the same image in `X`:
  `point false e ≫ ν (branch false e) = point true e ≫ ν (branch true e)`.
- `injective_point`: the `2 · numNodes` branch points are pairwise distinct
  points of the disjoint union of the `C i`. Formally, the map
  `(b, e) ↦ ⟨branch b e, point b e (the point of Spec k)⟩` into
  `Σ i, C i` is injective.
- `injective_app`: for every open `U` of `X`, the map sending
  `f ∈ Γ(X, U)` to the family `((ν i).app U f)ᵢ` of its pullbacks to
  `Γ(C i, (ν i)⁻¹ U)` is injective.
- `exists_app_eq`: for every open `U` of `X` and every family
  `g i ∈ Γ(C i, (ν i)⁻¹ U)` such that, for each node `e` whose image point lies
  in `U`, the values of `g (branch false e)` and `g (branch true e)` at the two
  branch points over `e` are equal in `Γ(Spec k, ⊤) = k`, there is
  `f ∈ Γ(X, U)` with `(ν i).app U f = g i` for every `i`. The values are the
  maps `(point b e).appLE`; the hypotheses `h₀`, `h₁` say that the branch
  points lie in the preimages of `U`, i.e. that the node lies in `U`.

The last two conditions say that the structure sheaf of `X` is the equalizer
of the two maps
`ν_* 𝒪_C ⇉ ⊕_e (x_e)_* k`, `h ↦ (h(point false e))_e` and
`h ↦ (h(point true e))_e`, where `C = ∐ᵢ C i`, `ν : C ⟶ X` is induced by the
`ν i` and `x_e ∈ X(k)` is the image of the node `e`. Equivalently
`0 → 𝒪_X → ν_* 𝒪_C → ⊕_e (x_e)_* k`, with the right map the difference of the
two values, is exact.

The structure does not record that `ν` is surjective or that it is an
isomorphism over the complement of the images of the branch points. Both can
be derived from the conditions above. A point of `X` outside the image of the
finite, hence closed, morphism `ν` would have a nonempty open neighbourhood
`U` with empty preimage, so `injective_app` would force `Γ(X, U) = 0`, which is impossible for a
nonempty open `U`. Over
an affine open `V` containing no image of a branch point, each `(ν i)⁻¹ V` is
affine, and the two conditions say that pullback is a ring isomorphism
`Γ(X, V) ≅ ∏ᵢ Γ(C i, (ν i)⁻¹ V)`, so that `∐ᵢ (ν i)⁻¹ V ⟶ V` is an
isomorphism.

A component need not carry a branch point. For example, a smooth proper
geometrically connected curve `p : X ⟶ Spec k` has the presentation with one
component `C 0 = X`, `c 0 = p`, `ν 0 = 𝟙 X` and no nodes.

## The base change `NodalNormalization.baseChange`

For `D : NodalNormalization p`, a component index `i` and a scheme `T` over
`k` (an object of `Over (Spec k)`), `D.baseChange i T` is the base change
`C i ×_k T ⟶ X ×_k T` of `ν i`, defined as `pullback.map` of `ν i`, the
identity of `T` and the identity of `Spec k`. It is the morphism used to pull
back a line bundle on `X ×_k T` to `C i ×_k T`. The identity
`NodalNormalization.baseChange_snd` says that it preserves the projection to `T`.

## Relation to the sources

- Bosch, Lütkebohmert and Raynaud, *Néron Models* (1990), registered as
  `bosch-lutkebohmert-raynaud-1990-neron-models` (printed page `p` is PDF page
  `p + 7`), §9.2, Definition 6 and Example 8 with its proof (printed
  pp. 245–247): for a semi-stable curve `X` over an algebraically closed
  field `K`, with irreducible components `X₁, …, X_r` and normalizations
  `X̃ᵢ`, the normalization `π : X̃ = ∐ X̃ᵢ ⟶ X` has proper smooth components,
  the quotient of unit sheaves `π_* 𝒪_X̃^× / 𝒪_X^×` is concentrated at the
  double points `x₁, …, x_s`, and over each `x_j` lie exactly two points
  `x̃_{j1}, x̃_{j2}` of `X̃`. The structure `NodalNormalization` records the
  normalization with these points: the `C i` play the role of the `X̃ᵢ`, the
  nodes those of the double points, and `point false e`, `point true e` those
  of `x̃_{e1}, x̃_{e2}`.
- The Stacks Project, Chapter *Algebraic Curves* (tag 0BRV), registered as
  `stacks-project-ed88ff78-algebraic-curves`: Example 15.2 (tag 0C1J) defines
  the glueing of two `k`-points `a, b` of a curve `X'` by a finite morphism
  `f : X' ⟶ X` with additive exact sequence
  `0 → 𝒪_X → f_* 𝒪_{X'} → x_* k → 0`, the right map being
  `h ↦ h(a) - h(b)`. Lemma 16.3 (tag 0C1X) and Definition 16.2 (tag 0C1W)
  show that, over an algebraically closed field, near a node the
  normalization is such a glueing of two points; Lemma 19.11 (tag 0CBW)
  describes a split node by its two rational preimages in the normalization.
  The equalizer conditions `injective_app` and `exists_app_eq` are the left
  exactness of these additive sequences, for all nodes at once.
- Daniel Ferrand, *Conducteur, descente et pincement*, Bull. Soc. Math.
  France 131 (2003), registered as
  `ferrand-conducteur-descente-pincement-2003`, introduction (pp. 554–555,
  with the definition of a *pincement* on p. 555) and Théorème 5.4 (p. 570):
  the scheme `X` is the pinching of `C = ∐ᵢ C i` along the finite morphism
  from the disjoint union of the `2 · numNodes` branch points onto the
  `numNodes` nodes, the ringed space `C ⊔_{Y'} Y` with `Y'` the branch points
  and `Y` the nodes. Its structure sheaf is the fibre product of `ν_* 𝒪_C`
  and the functions on the nodes over the functions on the branch points,
  which is the equalizer description above.

The packaging as a structure with finitely many components indexed by
`Fin numComponents`, finitely many nodes indexed by `Fin numNodes`, and the
equalizer formulated on sections over every open of `X`, is internal to the
Library.
