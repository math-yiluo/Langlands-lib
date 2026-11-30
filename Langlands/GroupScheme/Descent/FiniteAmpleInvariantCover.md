# Invariant quasi-affine covers along finite flat covers

## Statement

`FiniteAmpleGroupSchemeDescentStatement` concerns affine schemes `B` and `S`, a finite, flat
and surjective morphism `p : S ⟶ B`, and an actual group scheme `G` over `S` whose underlying
scheme is noetherian and carries an ample line bundle `L` (`LineBundle.IsAmple`). If the
structure morphism of `G` is smooth, separated, locally of finite type and quasi-compact, then
every Čech datum `D : Datum p G` has a solution `t : Solution D` whose structure morphism
`t.obj.X.hom` has the same four properties. The theorem `finiteAmpleGroupSchemeDescent` proves
it. All schemes lie in one universe `u`.

## Proof

Write `R` for the relation scheme of `D`, with the endpoint maps `D.source` and `D.target`
to `G` (module `Langlands.GroupScheme.Descent.DatumRelation`).

1. Point relations. `relation_symm`, applied to the identity of `R`, gives a morphism
   `R ⟶ R` exchanging the two endpoints; `relation_trans`, applied to the two projections
   of the fibre product of `D.target` and `D.source`, gives a composition morphism. Since
   points of a fibre product of schemes lift pairs of points with equal images
   (`Scheme.Pullback.exists_preimage_pullback`), the set relation "`r` is a point of `R`
   with source `x` and target `y`" is symmetric and transitive on points
   (`exists_point_symm`, `exists_point_trans`); `relation_refl` makes it reflexive.
2. The core of a set. For a set `U` of points of `G`, `coreSet U` is the complement of
   `D.source '' (D.target ⁻¹' Uᶜ)`: the points all of whose related points lie in `U`
   (`mem_coreSet`). Reflexivity gives `coreSet U ⊆ U`, and symmetry and transitivity give
   `D.source ⁻¹' coreSet U = D.target ⁻¹' coreSet U` (`source_preimage_coreSet`).
3. Finiteness. `D.source` is a base change of the first projection of `S ×_B S`, which is a
   base change of `p`; hence it is finite. A finite morphism is a closed map, so the core of
   an open set is open (`core`, with `source_preimage_core`); and its fibres are finite
   (`Scheme.Hom.finite_preimage_singleton`), so the points related to a given point form a
   finite set (`finite_orbit`).
4. Invariant quasi-affine opens. Given a point `x`, the ample bundle gives an affine open `U`
   containing the finite set of points related to `x`
   (`exists_isAffineOpen_of_finite_of_ample`). Its core contains `x`, is invariant, and is
   quasi-compact because `G` is noetherian. As a quasi-compact open of the affine scheme `U`
   it is quasi-affine (`Scheme.IsQuasiAffine.of_isImmersion`). This is
   `exists_invariantQuasiAffineOpens_of_ample`.
5. Effectivity. A noetherian scheme is quasi-separated, and a finite morphism is
   quasi-compact, so `InvariantQuasiAffineOpens.schemeSolution` glues the quotients of these
   invariant opens into a scheme solution (`schemeSolutionOfAmple`), and
   `SchemeSolution.exists_fpqcSolution` turns it into a group-scheme solution and descends
   the four properties of the structure morphism along `p` (`exists_solution_of_ample`).

## Provenance

This is the effectivity criterion of Bosch, Lütkebohmert and Raynaud, *Néron Models* (1990),
§6.2 Example B, printed p. 141 (PDF p. 148): for a Galois covering of affine schemes and a
quasi-separated scheme with a descent datum, the descent is effective when each orbit is
contained in a quasi-affine open, since the intersection of the translates of such an open is
an invariant quasi-affine open; this is the condition of §6.1 Theorem 6(b), printed p. 136 (PDF p. 143). The
module replaces the intersection of translates by the core of an affine neighbourhood of the
finite set of related points, which works for any finite, flat and surjective `p` without a
Galois group. The affine neighbourhood of a finite set comes from an ample line bundle, as in
the quasi-projective case mentioned there; in §6.5, proof of Theorem 1, printed p. 160
(PDF p. 167), the same condition is used to descend a smooth group scheme along a finite field
extension. The literature ID is `bosch-lutkebohmert-raynaud-1990-neron-models` and the
retained file SHA-256 is
`16d0701b4192ae9db91d083c1df69c0492b00a994aee7bcb0abca365d859d529`.
