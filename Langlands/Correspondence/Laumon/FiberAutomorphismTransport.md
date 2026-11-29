# Automorphisms of fibre functors at geometric points with different fields

Let `s : Spec Ω ⟶ Y` be a geometric point of a scheme `Y` and `ψ : Ω →+* Ω'` a homomorphism of
separably closed fields. A point of the fibre of a finite étale cover of `Y` at the geometric
point `Spec ψ ≫ s` factors uniquely through a point of the fibre at `s`, so the two fibre
functors are isomorphic and their automorphism groups, the fundamental groups `π₁(Y, s)` and
`π₁(Y, Spec ψ ≫ s)`, are identified. The module
`Langlands.Correspondence.Laumon.FiberAutomorphismTransport` expresses this identification as a
relation `ActRel ψ b b'` between automorphisms of the two fibre functors, stated through the
underlying morphisms of the points of the fibres, and proves that weil-conjectures's
homomorphisms `Scheme.FiniteEtale.pullbackPathHom` respect it. With `ψ = id` the relation
compares automorphisms of the fibre functors at two geometric points that are equal as morphisms
but are given by different expressions, such as the two sides of a commutative square. The
relation is derived from the definitions of weil-conjectures's fibre functors; it serves to
compare monodromy at the geometric point of an end of `𝔾_m` with monodromy at geometric points
over a Laurent series field, as in the passage between a covering and its inverse image in Katz
(1986), pp. 77–79.

All declarations are in the namespace `AlgebraicGeometry.Scheme.FiniteEtale`. The fields `Ω`,
`Ω'`, `Ω''` are separably closed and in the universe of the schemes.

## Statements

- `specMap_comp_left_comp`: for `ψ : Ω →+* Ω'`, `s : Spec Ω ⟶ Y`, a finite étale cover `P` of `Y`
  and a point `z` of its fibre at `s`, the morphism `Spec ψ ≫ z.left` lies over `Spec ψ ≫ s`.
- `existsUnique_specMap_comp_left`: every point `z'` of the fibre of `P` at `Spec ψ ≫ s` is
  `Spec ψ ≫ z.left` for a unique point `z` of the fibre at `s`.
- `left_injective_of_specMap_comp`: two points `z₁`, `z₂` of the fibre at `s` with
  `Spec ψ ≫ z₁.left = Spec ψ ≫ z₂.left` are equal.
- `ActRel ψ b b'`, for `b : Aut (fiber s)` and `b' : Aut (fiber s')` with `s : Spec Ω ⟶ Y` and
  `s' : Spec Ω' ⟶ Y`: for every finite étale cover `P`, every point `z` of its fibre at `s` and
  every point `z'` of its fibre at `s'` with `z'.left = Spec ψ ≫ z.left`, one has
  `(b' • z').left = Spec ψ ≫ (b • z).left`. The definition does not assume
  `s' = Spec ψ ≫ s`; the lemmas that need it take it as a hypothesis `hs`.
- `ActRel.one`, `ActRel.mul`: the identities are related, and products of related automorphisms
  are related.
- `ActRel.inv`: if `s' = Spec ψ ≫ s`, inverses of related automorphisms are related.
- `ActRel.mem_fiberKernel_iff`: if `s' = Spec ψ ≫ s` and `ActRel ψ b b'`, then `b` acts
  trivially on the fibre of `P` at `s` if and only if `b'` acts trivially on its fibre at `s'`
  (`fiberKernel` of `Langlands.CategoryTheory.Galois.FiberActionKernel`).
- `ActRel.eq_right`, `ActRel.eq_left`: if `s' = Spec ψ ≫ s`, an automorphism at `s` is related
  to at most one automorphism at `s'`, and an automorphism at `s'` to at most one at `s`.
- `ActRel.trans`: for `ψ' : Ω' →+* Ω''` and `s' = Spec ψ ≫ s`, `ActRel ψ b b'` and
  `ActRel ψ' b' b''` give `ActRel (ψ'.comp ψ) b b''`.
- `specMap_ofHom_id`: `Spec` of the identity homomorphism of a commutative ring is the identity
  morphism.
- `ActRel.refl`: `ActRel (RingHom.id Ω) b b`.
- `ActRel.exists_of_eq`: if `s = s'` (two geometric points with the same field), every
  automorphism at `s` is related along the identity to some automorphism at `s'`.
- `ActRel.symm`: along the identity, `ActRel (RingHom.id Ω) b b'` gives
  `ActRel (RingHom.id Ω) b' b`.
- `ActRel.id_trans`, `ActRel.trans_id`: composition of a relation along `ψ` with a relation along
  the identity, before (for geometric points `s' = s` with field `Ω`) or after (for
  `t = Spec ψ ≫ s`), is a relation along `ψ`.
- `fiberExtendIso ψ s : fiber s ≅ fiber (Spec ψ ≫ s)`: the isomorphism of fibre functors sending
  a point `z` to the point with underlying morphism `Spec ψ ≫ z.left`
  (`fiberExtendIso_hom_app_left`).
- `ActRel.exists_right`, `ActRel.exists_left`: if `s' = Spec ψ ≫ s`, every automorphism at `s`
  is related to an automorphism at `s'`, and every automorphism at `s'` is related to an
  automorphism at `s`.
- `pullbackPathHom_smul_left`: for `f : X ⟶ Y`, a geometric point `y` of `X`, `a : Aut (fiber y)`
  and a point `z` of the fibre of `P` at `y ≫ f`, the underlying morphism of
  `pullbackPathHom f y a • z` is the underlying morphism of `a • (z, y)` followed by the first
  projection `P ×_Y X ⟶ P`, where `(z, y)` is the point `(pullbackFiberIso f y).inv.app P z` of
  the base change.
- `ActRel.pullbackPathHom`: for `f : X ⟶ Y`, geometric points `y : Spec Ω ⟶ X` and
  `y' = Spec ψ ≫ y`, and `ActRel ψ a a'`, the automorphisms `pullbackPathHom f y a` and
  `pullbackPathHom f y' a'` are related along `ψ`.
- `actRel_pullbackPathHom_comp`: for `f : X ⟶ Y`, `g : Y ⟶ Z`, a geometric point `y` of `X` and
  `a : Aut (fiber y)`, the automorphisms `pullbackPathHom g (y ≫ f) (pullbackPathHom f y a)` at
  `(y ≫ f) ≫ g` and `pullbackPathHom (f ≫ g) y a` at `y ≫ f ≫ g` are related along the identity.
- `actRel_pullbackPathHom_of_eq`: for equal morphisms `f = f'`, the automorphisms
  `pullbackPathHom f y a` and `pullbackPathHom f' y a` are related along the identity.

## Proofs

- `existsUnique_specMap_comp_left` is weil-conjectures's `existsUnique_lift_of_isSepClosed`
  (a lift of `ρ ≫ c` along an étale morphism factors uniquely through a lift of `c`, the field
  `Ω` being a strictly henselian local ring), applied to the étale `Y`-scheme `P`;
  `left_injective_of_specMap_comp` is its uniqueness part.
- `ActRel.one` and `ActRel.mul` follow from the definition, the action of a product being the
  composite of the actions.
- `ActRel.inv`: given `z` and `z'` with `z'.left = Spec ψ ≫ z.left`, write
  `(b'⁻¹ • z').left = Spec ψ ≫ w.left` by `existsUnique_specMap_comp_left`. The relation for
  `w` and `b'⁻¹ • z'` gives `z'.left = Spec ψ ≫ (b • w).left`, so `b • w = z` by injectivity and
  `w = b⁻¹ • z`.
- `ActRel.mem_fiberKernel_iff`: every point at `s'` comes from a point at `s` and conversely
  every point `z` at `s` gives the point `Spec ψ ≫ z.left` at `s'`; the relation and injectivity
  transfer `b • z = z` and `b' • z' = z'` to each other.
- `ActRel.eq_right`, `ActRel.eq_left`: if `b` is related to `b₁'` and `b₂'`, then `1 = b⁻¹ b` is
  related to `b₁'⁻¹ b₂'`, which therefore acts trivially on every fibre and is the identity
  (`eq_one_of_forall_mem_fiberKernel`); symmetrically on the left.
- `ActRel.trans`: `Spec (ψ' ∘ ψ) = Spec ψ' ≫ Spec ψ`, and the two relations are applied to `z`,
  the point `Spec ψ ≫ z.left` at `s'` and `z''`.
- `ActRel.refl`, `ActRel.exists_of_eq`, `ActRel.symm`, `ActRel.id_trans`, `ActRel.trans_id`: by
  `specMap_ofHom_id`, points related along the identity have the same underlying morphism;
  the last two are `ActRel.trans` with `ψ ∘ id = ψ` and `id ∘ ψ = ψ`.
- `fiberExtendIso`: the map `z ↦ Spec ψ ≫ z.left` is bijective by
  `existsUnique_specMap_comp_left` and natural by associativity of composition.
- `ActRel.exists_right`, `ActRel.exists_left`: the conjugate of `b` by `fiberExtendIso ψ s`
  (`Iso.conjAut`), and the conjugate of `b'` by its inverse, are related to `b` and to `b'` by
  the description of `fiberExtendIso` on points.
- `pullbackPathHom_smul_left` holds by the definition of `pullbackPathHom` through
  `pullbackPathIso`.
- `ActRel.pullbackPathHom`: by `pullbackPathHom_smul_left` it suffices to relate the points
  `(z', y')` and `(z, y)` of the base change; their underlying morphisms into `P ×_Y X` have the
  same two projections after composition with `Spec ψ`, so `ActRel ψ a a'` applies to them, and
  composing with the first projection gives the claim.
- `actRel_pullbackPathHom_comp` is weil-conjectures's `pullbackPathIso_comp` read on underlying
  morphisms, the transports along the equalities of geometric points not changing them
  (`eqToIso_fiber_hom_app_left`).
- `actRel_pullbackPathHom_of_eq`: after substituting the equality it is `ActRel.refl`.
