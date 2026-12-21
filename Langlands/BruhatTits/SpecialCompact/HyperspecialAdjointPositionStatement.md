# Adjoint conjugates of hyperspecial subgroups in good position (statement)

Module `Langlands.BruhatTits.SpecialCompact.HyperspecialAdjointPositionStatement` contains one
predicate, one proposition definition and no proof:

- `Langlands.BruhatTits.SpecialCompact.IsHyperspecialModelInGoodPosition`, a predicate on a model
  of `G` and a split subtorus of `G`;
- `Langlands.BruhatTits.SpecialCompact.HyperspecialAdjointPositionStatement` (universe
  parameter `u`), the proposition.

Let `F` be a nonarchimedean local field, `G` a connected reductive group over `F`, `G_ad` its
adjoint group and `A ⊂ G` a split torus. Two hyperspecial subgroups `K, K'` of `G(F)` whose
vertices lie in apartments of maximal split tori containing `A` are assumed conjugate under some
`x ∈ G_ad(F)`. The proposition says that they are then conjugate under an element of `G_ad(F)`
acting as the identity on `A`.

## Source

C. Mœglin and J.-L. Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
Progress in Mathematics 317, Birkhäuser, 2016, source
`moeglin-waldspurger-2016-twisted-stabilization-2`, SHA-256
`d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`, §VI.2.2, proof of assertion
(5) (printed pp. 624–625). There `M₀` is a minimal Levi subgroup over a number field, `v` a place
outside a finite set `V`, and `K'_v, K''_v` are hyperspecial subgroups of `G(F_v)` in good position
relative to `M₀`. Write `o'_v, o''_v` for their hyperspecial vertices in the building of `G_AD`
over `F_v` and `𝒮_v` for the set of maximal `F_v`-split subtori of `M₀`. Good position means
that `o'_v ∈ A(S')` and `o''_v ∈ A(S'')` for some `S', S'' ∈ 𝒮_v`, where `A(S)` is the apartment
of `S`. Assume `K''_v = ad(g_v)(K'_v)` with `g_v ∈ G(F_v)`. The argument runs as follows.

1. Both `A(S'')` and `A(ad(g_v)S')` contain the hyperspecial vertex `o''_v`, so `S''` and
   `ad(g_v)S'` are conjugate under `K''_v`: `S'' = ad(h_v g_v)(S')` with `h_v ∈ K''_v`.
2. `𝒮_v` is a single `M₀(F_v)`-conjugacy class: `S' = ad(r_v)(S'')` with `r_v ∈ M₀(F_v)`. Then
   `h_v g_v r_v` normalizes `S''`.
3. Every element of the Weyl group of `S''` has a representative in `K''_v`, so the normalizer of
   `S''` in `G(F_v)` lies in `K''_v` times the centralizer of `S''`, which is contained in
   `M₀(F_v)`.
4. Hence `g_v = k_v m_v` with `k_v ∈ K''_v` and `m_v ∈ M₀(F_v)`, and `K''_v = ad(m_v)(K'_v)`.

## Setting and notation from the Library

- `IsNonarchimedeanLocalField F`, `𝒪[F]`, `𝓀[F]`, `LocalFieldIntegralModel F G` (module
  `Langlands.GroupScheme.IntegralModel.LocalField`, the abbreviation of `IntegralModel ↥𝒪[F] F G`)
  and `M.integralPoints ⊆ G(F)` are as in
  `Langlands.BruhatTits.Cartan.HyperspecialModelTorusCartanStatement`. A model whose special fibre
  is connected reductive is a reductive group scheme over `𝒪[F]`, and `M.integralPoints` is a
  hyperspecial subgroup of `G(F)`.
- `IsAdjointQuotient p` (module `Langlands.GroupScheme.Adjoint.Quotient`), for `p : G ⟶ Gad`,
  says that `G` is connected reductive and `Gad` is adjoint. It also says that `p` is flat,
  surjective and locally of finite presentation, that its kernel is the scheme-theoretic centre
  of `G`, and that `p` has the group and scheme quotient universal properties.
- `hp.innerAction` (module `Langlands.GroupScheme.Adjoint.InnerAction`) is the action of `Gad`
  on `G` by group automorphisms, descended from conjugation along `p`. It acts on the points of
  `G` over every scheme `T` over `F`. By `IsAdjointQuotient.innerAction_act_lift`, on a point
  `p(h)` it acts by `g ↦ h g h⁻¹`. Points of `Gad` need not lift, since `G(F) → G_ad(F)` is not
  surjective in general. For `x : rationalPoints Gad`, `hp.innerAction.act x` is the automorphism
  `Ad(x)` of `G(F) = rationalPoints G`.
- `IsSplitSubtorus i` (module `Langlands.GroupScheme.Rational.SplitTorus`) says that
  `i : A.toGrp ⟶ G` is a closed subgroup with split-torus source. `IsMaximalSplitTorus`,
  `IsSplitTorus`, `IsClosedSubgroup` and `M.genericTorusMap S j` (the generic fibre of
  `j : S → M`) are as in `Langlands.BruhatTits.Cartan.HyperspecialModelTorusCartanStatement`.

## The predicate

`IsHyperspecialModelInGoodPosition M i` holds for a model `M : LocalFieldIntegralModel F G` and
`i : A.toGrp ⟶ G` when both of the following hold.

- The special fibre `(GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] 𝓀[F])).obj M.group` is
  connected reductive.
- There are a commutative group scheme `S` over `Spec 𝒪[F]` and `j : S.toGrp ⟶ M.group` with
  `IsSplitTorus S.toGrp`, `IsClosedSubgroup j`, maximal split special fibre and
  `IsMaximalSplitTorus (M.genericTorusMap S j)`, together with a homomorphism `f` from `A` to the
  base change of `S` to `F` such that `f ≫ M.genericTorusMap S j = i`.

The pair `(S, j)` is a maximal split torus of the model in the sense of Getz–Hahn, Appendix B.5,
as in `Langlands.BruhatTits.Cartan.HyperspecialModelTorusCartanStatement`. The hyperspecial
vertex of `M.integralPoints` lies in the apartment of a maximal split torus `S_F` exactly when
`S_F` extends to such a pair `(S, j)`. The last clause says that the generic fibre `S_F`
contains `A`.

**Relation to good position relative to `M₀`.** Take `i` to be the split component `A_{M₀}` of
a Levi subgroup `M₀`, with `M₀ = Z_G(A_{M₀})`. A maximal split torus `S_F` of `G` lies in `M₀`
exactly when it contains `A_{M₀}`. If `S_F ⊆ M₀`, then `S_F · A_{M₀}` is a split torus, so
`S_F ⊇ A_{M₀}` by maximality. Conversely `S_F ⊇ A_{M₀}` gives `S_F ⊆ Z_G(A_{M₀}) = M₀`. A maximal
split torus of `G` lying in `M₀` is a maximal split torus of `M₀`. So the predicate for
`i = A_{M₀}` is the condition of Mœglin–Waldspurger: the vertex of `K` lies in `A(S)` for some
`S ∈ 𝒮_v`. The predicate is stated for an arbitrary split subtorus `A`.

## Statement

**Data.** A universe `u`; a field `F : Type u` with `ValuativeRel F`, `TopologicalSpace F` and
`IsNonarchimedeanLocalField F`; group schemes `G, Gad` over `Spec F` and `p : G ⟶ Gad`; a
commutative group scheme `A` over `Spec F` and `i : A.toGrp ⟶ G`; models
`M, M' : LocalFieldIntegralModel F G`; a point `x : rationalPoints Gad`.

**Hypotheses.**

- `hp : IsAdjointQuotient p` and `IsSplitSubtorus i`.
- `IsHyperspecialModelInGoodPosition M i` and `IsHyperspecialModelInGoodPosition M' i`.
- `hp.innerAction.act x '' M.integralPoints = M'.integralPoints`, that is, `Ad(x)K = K'` for
  `K = M.integralPoints` and `K' = M'.integralPoints`.

**Conclusion.** There is `m : rationalPoints Gad` such that both of the following hold.

- For every scheme `T` over `Spec F` and every point `z : T ⟶ A.toGrp.X`,
  `hp.innerAction.act (Over.homMk T.hom ≫ m) (z ≫ i.hom.hom) = z ≫ i.hom.hom`. The point
  `Over.homMk T.hom ≫ m` is `m` pulled back to `T`, so `Ad(m)` is the identity on `A` as a
  subgroup scheme, not only on `A(F)`.
- `hp.innerAction.act m '' M.integralPoints = M'.integralPoints`, that is, `Ad(m)K = K'`.

## Remarks on the formalization

- **Adjoint group.** Mœglin–Waldspurger conjugate by `g_v ∈ G(F_v)` and obtain `m_v ∈ M₀(F_v)`.
  Here the conjugating element `x` lies in `G_ad(F)`, so `Ad(x)` need not be inner by an element
  of `G(F)`, and the conclusion records the action of `m` on `A` instead of membership in a
  Levi subgroup. The argument above carries over to `G_ad`. Points 1 and 2 use only `K'` and
  `M₀(F)`. In point 3 one uses that the normalizer of `S''` in `G_ad(F)` is the product of the
  image of `K'' ∩ N_G(S'')(F)` with the elements of `G_ad(F)` centralizing the image of `S''`.
  This holds because the relative Weyl groups of `G` and `G_ad` coincide. Over an algebraic
  closure, the centralizer of the image of `S''` in `G_ad` is the image of `Z_G(S'')`, so its
  elements act trivially on `S'' ⊇ A`. The element `r_v` of point 2 lies in `Z_G(A)(F)` and acts
  trivially on `A` too.
- **What the conclusion is for.** An automorphism of `G` that is the identity on `A = A_{M₀}`
  preserves `M₀ = Z_G(A_{M₀})`, every Levi subgroup containing `M₀` and every parabolic subgroup
  containing `M₀`. It also induces the identity on `𝔞_{M₀}`. These are the properties used to
  transport weighted orbital integrals from `K` to `K'`.
- **Quantifiers.** The proposition ranges over every nonarchimedean local field, including
  positive characteristic, every adjoint quotient and every split subtorus. Mœglin–Waldspurger work
  with the completions of a number field.

This file states the proposition and does not prove it.
