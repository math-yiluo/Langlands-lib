# Weil sheaves without punctual subsheaves on a curve

Module `Langlands.Correspondence.Laumon.PunctualFreeDirectImage`, namespace
`Langlands.Henniart.Laumon`. Let `C` be a smooth integral curve over a finite field `k₀` (not
necessarily geometrically connected), `ℓ` a prime invertible in `k₀`, and `H` a Weil sheaf on
`C` which is lisse on a nonempty quasi-compact open `j : U ⟶ C` missing only finitely many closed
points, and all of whose subsheaves with finite support vanish. This module proves, with no
complex in sight, the specialization property used in Laumon 1987, Lemme (2.2.1.1), p. 155,
whose proof takes the absence of punctually supported sections of the cohomology sheaf `𝓗⁻¹` of a
perverse sheaf from [B-B-D] §4.0, (4.0.1)–(4.0.2), pp. 101–102: at every closed point `z` the geometric stalk `H_z` has dimension at
most the rank of `H` on `U`, and `H` is lisse near `z` when the two agree. The argument is the
classical one. `H` embeds in `j_* j^* H`; the stalk of `j_* j^* H` at a point outside `U` is the
space of inertia invariants of the generic stalk, of dimension at most the rank; and in case of
equality `j_* j^* H` is lisse near `z` and the embedding is an isomorphism there.

## Stalks and monomorphisms

Let `X` be locally of finite type over `k₀`.

- `finrank_stalk_le_of_mono`: for a monomorphism `A ⟶ B` of Weil sheaves on `X`, the stalk of `A`
  at a closed point has dimension at most that of `B`. The stalk maps of a monomorphism are
  injective (weil-conjectures' `WeilSheaf.injective_stalkAtMap`).
- `isIso_of_mono_of_finrank_stalk_eq`: a monomorphism `f : A ⟶ B` such that `A` and `B` have
  stalks of the same dimension at every closed point is an isomorphism. The stalk maps of `f` are
  injective, hence bijective. The stalk maps of the cokernel projection are surjective
  (`WeilSheaf.surjective_stalkAtMap`) and vanish on the image of `f`, so every closed stalk of the
  cokernel vanishes. A Weil sheaf with empty support is zero
  (`WeilSheaf.isZero_of_support_eq_empty`), so `f` is an epimorphism, hence an isomorphism.

## The unit is a monomorphism

- `isSplitMono_map_unit_app`: for an adjunction `adj : F ⊣ G` and an object `X`, the image
  `F (adj.unit.app X)` of the unit `X ⟶ G (F X)` is a split monomorphism, with retraction the
  counit at `F X` (triangle identity).
- `mono_of_mono_upperStar_map`: let `j : U ⟶ C` be an open immersion over `k₀` such that only
  finitely many closed points of `C` lie outside its image, and let `H` be a Weil sheaf on `C`
  all of whose subsheaves with finite support are zero. A morphism `η : H ⟶ E` with `j^* η` mono
  is mono. Let `N` be the kernel of `η`. Since `j^* η ∘ j^*(N ⟶ H) = j^*(η ∘ (N ⟶ H)) = 0` and
  `j^* η` is mono, `j^*(N ⟶ H) = 0`. As `j^*` is exact, hence preserves
  monomorphisms (weil-conjectures, `WeilSheaf/UpperStarExact.lean`), this forces `j^* N = 0`. The stalks of `N` at closed points of
  `U` are those of `j^* N` (`finrank_stalk_upperStar`), so the support of `N` lies in the finite
  set of closed points outside `U`. By hypothesis `N = 0`, and `η` is mono.
- `mono_upperStarLowerStarAdjunction_unit_app`: under the same hypotheses with `j` quasi-compact,
  the unit `(upperStarLowerStarAdjunction j).unit.app H : H ⟶ j_* j^* H` of the adjunction
  `j^* ⊣ j_*` of Weil sheaves is a monomorphism. Its restriction `j^*` of the unit is split mono
  by `isSplitMono_map_unit_app`, so `mono_of_mono_upperStar_map` applies.
- `exists_mono_directImage_upperStar`: the existential form of the previous item, giving some
  monomorphism `H ⟶ j_* j^* H` (the unit); this is the form used in module
  `PunctualFreeSpecialization`.

## Specialization at a closed point

- `exists_finrank_stalk_le_of_mono_directImage`: let `C` be a smooth integral curve over `k₀`,
  locally of finite type, `j : U ⟶ C` a nonempty quasi-compact open, and `H` a Weil sheaf on `C`
  with `j^* H` lisse and a monomorphism `η : H ⟶ j_* j^* H`. Then every closed point `z` of `C`
  has a closed point `y` of `U` with `dim H_z ≤ dim (j^* H)_y`. If moreover equality holds, there
  are a scheme `W` over `k₀` and an open immersion `ι : W ⟶ C` over `k₀` whose image contains `z`,
  with `ι^* H` lisse.

  Proof. If `z` lies in `U`, take `y` the point of `U` over `z`. The stalks of `H` at `z` and of
  `j^* H` at `y` agree (`finrank_stalk_upperStar`), and `ι = j` works. Otherwise
  `exists_finrank_stalk_directImage_le_of_isLisse` (module `CurveBoundaryLisse`) gives `y` with
  `dim (j_* j^* H)_z ≤ dim (j^* H)_y`, and `dim H_z ≤ dim (j_* j^* H)_z` by
  `finrank_stalk_le_of_mono`. In case of equality, `dim H_z = dim (j_* j^* H)_z`, and the same
  result gives an open immersion `ι : W ⟶ C` whose image contains `z` and consists of `z` and
  points of `U`, with `ι^* j_* j^* H` lisse. The restriction `ι^* η` is a monomorphism (`ι^*`
  preserves monomorphisms). Its source and target have stalks of the same dimension at every
  closed point `w` of `W`. At the point over `z` this is the equality above. At a point over
  `u ∈ U`, the stalk of `j_* j^* H` at `j(u)` is that of `j^* H` at `u`
  (`WeilSheaf.nonempty_equiv_stalk_directImage`), which is that of `H` at `j(u)`.
  Stalks are unchanged by `ι^*` (`finrank_stalk_upperStar`), so `isIso_of_mono_of_finrank_stalk_eq`
  makes `ι^* η` an isomorphism, and `ι^* H` is lisse.
