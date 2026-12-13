# Rank one at a finite set of places under translation by the integral levels only

The module `Langlands.Covering.KazhdanPatterson.KPThetaSemilocalWhittakerRankOneReduction` reduces
the rank-one property of the Whittaker coefficient at a finite set `S` of finite places to its
case for vectors spherical away from `S`, by adding the finite places outside `S` one at a time
(Kazhdan and Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59, 1984, §II.2, p. 126). Five of its
lemmas assume that the space `W` of functions on the adelic cover is stable under right
translation by every element of the cover:

`∀ h, ∀ f ∈ W, R(h) f ∈ W`.

Their proofs translate only by elements of `D.liftedLevelAway ∅`, the image in the adelic cover of
the families lying in the lifted levels `D.liftedLevel v` at every place. These elements have
trivial archimedean components. This module proves the five lemmas under the weaker hypothesis

`∀ h ∈ D.liftedLevelAway ∅, ∀ f ∈ W, R(h) f ∈ W`,

with the same proofs. All other hypotheses and the conclusions are unchanged. The weaker hypothesis
holds for the span of the residues of compact-finite Eisenstein sections, a space that need not
be stable under arbitrary right translation (module
`Langlands.Covering.KazhdanPatterson.KPThetaSemilocalWhittakerRankOneKFiniteReduction`).

## Declarations

Each lemma has the name of the corresponding lemma of `KPThetaSemilocalWhittakerRankOneReduction`
with the suffix `_of_levelStable`.

- `kpWhittakerRankOneAt_insert_of_levelStable` (adding one place `w ∉ S`). The proof translates
  by elements of the lifted level away from `X = S ∪ insert w A`, to pass to the subspace `W'` of
  vectors right invariant under it. That lifted level lies in `D.liftedLevelAway ∅`
  (`liftedLevelAway_anti`), so `W` is stable under it.
- `kpWhittakerRankOneAway_insert_of_levelStable` (adding one place, for every `S` and every
  realization) applies the previous lemma.
- `exists_finset_forall_mul_eq_of_mem_jointIntertwiners_of_levelStable`: for every joint
  intertwiner `T` into `W` there is a finite set `A` with every `T y` right invariant under the
  lifted level away from `S ∪ A`. The proof applies right translation by an element `k` of the
  lifted level away from `S ∪ A` to `W`, to form the joint intertwiner `y ↦ R(k) (T y) - T y`;
  such a `k` lies in `D.liftedLevelAway ∅`.
- `kpWhittakerRankOneAway_finset_of_levelStable` (every finite set `A`, by induction on `A`).
- `exists_dual_forall_borelWhittakerCoefficient_eq_mul_of_levelStable` (one linear form for all
  joint intertwiners into `W` and all `e` trivial at the places of `S`).

The lemmas of `KPThetaSemilocalWhittakerRankOneReduction` that do not involve right translation of
`W` are used unchanged.
