# Composite covers

The proof of Katz (1986), Main Theorem (1.4.1), pp. 77–78, compares coverings of `𝔾_m` over a
field `K` with coverings of `𝔾_m` over a finite Galois extension `K'` after the inverse image
under the composite `𝔾_m,K' → 𝔾_m,K' → 𝔾_m,K` of the `N`-th power map and the extension of
constants; Katz passes from coverings of the source back to coverings of the target by descent
along the action of the group `μ_N(K') ⋊ Gal(K'/K)`. A covering of the source also gives a
covering of the target directly, by composition with that finite étale map. The module
`Langlands.Correspondence.Laumon.PushforwardCover` defines this composite cover for any finite
étale morphism and compares its monodromy with that of the cover one starts from. The statements
and proofs are derived and follow no source: they express that the fibre of a composite of
finite étale maps is the union, over the points `z` of the fibre of the first map, of the fibres
of the second at `z`.

Notation: `X`, `Y` are schemes in a universe `u`, `q : Y ⟶ X` is a finite étale morphism
(instances `IsFinite q`, `Etale q`), `Ω` is a separably closed field in `Type u`, `fiber s` is
weil-conjectures's fibre functor on the finite étale covers of a scheme at a geometric point
`s`, `pullbackPathHom q z : Aut (fiber z) →* Aut (fiber (z ≫ q))` is its homomorphism of
automorphism groups, and `fiberKernel F P` is the group of automorphisms of `F` acting trivially
on `F.obj P` (`Langlands.CategoryTheory.Galois.FiberActionKernel`). The cover of `X` given by `q`
itself is `ofFiniteEtaleHom q`, and `tautologicalPoint q z` is the point `z` of its fibre at
`z ≫ q` (`Langlands.Correspondence.Laumon.CoverStabilizer`).

## Definitions

- `pushforwardCover q Z`: for a finite étale cover `Z` of `Y`, the object
  `ofFiniteEtaleHom (Z.obj.hom ≫ q)` of the category of finite étale covers of `X`; its
  underlying scheme is that of `Z` and its structure morphism is `Z.obj.hom ≫ q`
  (`pushforwardCover_hom`).
- `pushforwardCoverProj q Z : pushforwardCover q Z ⟶ ofFiniteEtaleHom q`: the morphism of covers
  of `X` given by the structure morphism of `Z`.
- `pushforwardUnit q Z : Z ⟶ (pullback q).obj (pushforwardCover q Z)`: the morphism of covers of
  `Y` whose underlying morphism to the fibre product of `Z` and `Y` over `X` has components the
  identity of `Z` and the structure morphism of `Z`.
- `pushforwardPoint q z Z t`: for `z : Spec Ω ⟶ Y` and a point `t` of the fibre of `Z` at `z`,
  the point of the fibre of `pushforwardCover q Z` at `z ≫ q` with the same underlying morphism
  (`pushforwardPoint_left`).

## Statements

- `exists_pow_smul_eq_of_forall`: let a group `G` act on a finite set `S`, `g : G` and `p : ℕ`.
  If for every `s : S` there is `m` with `g ^ p ^ m • s = s`, then there is `m` with
  `g ^ p ^ m • s = s` for all `s`.
- `pullbackPathHom_smul_pushforwardPoint`: for `z : Spec Ω ⟶ Y`, an automorphism `h` of
  `fiber z`, a cover `Z` of `Y` and a point `t` of its fibre at `z`, the points
  `pullbackPathHom q z h • pushforwardPoint q z Z t` and `h • t` have the same underlying
  morphism.
- `mem_fiberKernel_of_pullbackPathHom_mem_fiberKernel_pushforwardCover`: if
  `pullbackPathHom q z h` lies in `fiberKernel (fiber (z ≫ q)) (pushforwardCover q Z)`, then `h`
  lies in `fiberKernel (fiber z) Z`.
- `ActRel.smul_left_eq`: if automorphisms `b`, `b'` of the fibre functors at geometric points
  `s`, `s'` of a scheme, with values in the same field, are related along the identity
  (`ActRel (RingHom.id Ω) b b'`, `Langlands.Correspondence.Laumon.FiberAutomorphismTransport`),
  and points `z`, `z'` of the fibres of a cover at `s`, `s'` have the same underlying morphism,
  then so have `b • z` and `b' • z'`.
- `exists_pow_mem_fiberKernel_pushforwardCover`: assume `X` and `Y` connected. Let `p : ℕ` and
  let `Z` be a cover of `Y` with `p`-group monodromy at every `z : Spec Ω ⟶ Y`
  (`HasPGroupMonodromy p z Z`, `Langlands.Correspondence.Laumon.ProPCoverComparison`). For
  `s : Spec Ω ⟶ X` and `g` in `fiberKernel (fiber s) (ofFiniteEtaleHom q)` there is `m` with
  `g ^ p ^ m ∈ fiberKernel (fiber s) (pushforwardCover q Z)`.

## Proofs

- `exists_pow_smul_eq_of_forall`: choose `m s` for each `s` and let `m` be the largest; a power
  of an element fixing `s` fixes `s`.
- `pullbackPathHom_smul_pushforwardPoint`: by `pullbackPathHom_smul_left`, the left side is the
  first projection of `h` applied to the point of the fibre of
  `(pullback q).obj (pushforwardCover q Z)` at `z` with components `t` and `z`. That point is the
  image of `t` under `pushforwardUnit q Z` (compare components), `h` is natural
  (`mulAction_naturality`), and `pushforwardUnit q Z` followed by the first projection is the
  identity.
- `mem_fiberKernel_of_pullbackPathHom_mem_fiberKernel_pushforwardCover`: for a point `t` of the
  fibre of `Z` at `z`, apply the previous statement and the hypothesis to
  `pushforwardPoint q z Z t`.
- `ActRel.smul_left_eq`: the definition of the relation, with `Spec (RingHom.id Ω) = 𝟙`.
- `exists_pow_mem_fiberKernel_pushforwardCover`: by `exists_pow_smul_eq_of_forall` it suffices to
  treat one point `w` of the fibre of the composite cover at `s`. Let `z = w ≫ Z.obj.hom`, a
  geometric point of `Y` with `z ≫ q = s`, and let `g'` be the automorphism of the fibre functor
  at `z ≫ q` related to `g` along the identity (`ActRel.exists_of_eq`). The image of `w` under
  `pushforwardCoverProj q Z` and `tautologicalPoint q z` have the same underlying morphism `z`,
  and `g` fixes the former; so `g'` fixes the tautological point and is
  `pullbackPathHom q z h` for some `h` (`stabilizer_tautologicalPoint_le_range`, which uses that
  `X` and `Y` are connected). Some power `h ^ p ^ m` acts trivially on the fibre of `Z` at `z`
  (`hasPGroupMonodromy_iff`, `Langlands.Correspondence.Laumon.TameExtendOverOrigin`). The point
  `w` is `pushforwardPoint q z Z t` for the point `t` of the fibre of `Z` at `z` with underlying
  morphism `w`, so `g' ^ p ^ m = pullbackPathHom q z (h ^ p ^ m)` fixes it by
  `pullbackPathHom_smul_pushforwardPoint`, and `g ^ p ^ m` fixes `w` (`ActRel.pow`,
  `ActRel.smul_left_eq`).
