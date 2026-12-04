# The full Steinberg group of a pinned split group

The module `Langlands.Covering.BrylinskiDeligne.PinnedFullSteinbergProjection`
projects the Steinberg group with all of the relations (A), (B) and (B′)
(`FullSteinbergGroup`, module
`Langlands.Covering.BrylinskiDeligne.FullSteinbergGroup`) built from integral
Chevalley data to the rational points of a split group with a pinning, and
lets the pinned torus act on it compatibly with conjugation. It imports that
module and `Langlands.Covering.BrylinskiDeligne.PinnedSteinbergTorusAction`;
all declarations are in the namespace `Langlands.Covering.BrylinskiDeligne`.
Every result holds over every field \(k\), for every split pinning and every
Chevalley model of it; no hypothesis on the root system (irreducibility or
rank) is made.

## Source

Robert Steinberg, *Lectures on Chevalley Groups*, AMS 2016, registered as
`steinberg-2016-lectures-chevalley-groups` (PDF SHA-256
`e3f9ab93111dd88ff3d944a951f4d39b7e08539f6a9b57f22fba0d9bbc19eb89`).
The opening of Chapter 6 (printed p. 43, PDF p. 56) introduces the relations
(A), (B), (B′) and (C) as "taken from the corresponding Chevalley group", and
Chapter 7, Theorem 10 (printed p. 49, PDF p. 62), considers the natural
homomorphism from the group defined by (A), (B), (B′) to the universal
Chevalley group. Chapter 3, Lemma 20(c) (printed p. 23, PDF p. 36) gives the
torus conjugation that the torus action models, and Chapter 7, property
(ix) (printed p. 49, PDF p. 62) gives the uniqueness of lifts of
automorphisms through a universal central extension. This module proves
that the signed root points satisfy the relations and constructs the
homomorphisms; it does not prove that the projection is surjective,
describe its kernel beyond the conditional statement
`ker_pinnedFullSteinbergProjection_of_injective`, or prove that it is a
universal central extension.

## The rank branch of the presentation data

The Library's `chevalleySteinbergData D r` is the Steinberg presentation data
of integral Chevalley data `D` in the rank branch `r`; only its `rank` field
depends on `r`, and `chevalleySteinbergData_withRank` records
`(chevalleySteinbergData D r).withRank r' = chevalleySteinbergData D r'`
(by `rfl`). The full Steinberg group does not depend on the rank branch of
its data, and the module uses `chevalleySteinbergData D .atLeastTwo`
throughout.

## The projections

`chevalleySteinbergData_satisfiesFullSteinbergRelations` combines the two
branches of the Library's `chevalleySteinbergData_satisfiesSteinbergRelations`:
the signed root points `M.steinbergX` of a Chevalley model \(M\) satisfy (A),
(B) and (B′) together. Transporting them along the pinned isomorphism
`p.chevalleyIso M` gives `pinnedSteinbergRoot_satisfiesFullSteinbergRelations`
and, from `chevalleySteinbergData_satisfiesTorusRelations`,
`pinnedSteinbergRoot_satisfiesTorusRelations` for the signed root points
`pinnedSteinbergRoot p M` of the supplied group.

`pinnedFullSteinbergProjection p M` is the homomorphism from
`FullSteinbergGroup k (chevalleySteinbergData D .atLeastTwo)` to
`rationalPoints G` sending each root generator \(x_\alpha(t)\) to the signed
root point (`pinnedFullSteinbergProjection_rootGenerator`), and
`pinnedFullTorusDefectProjection p M` is the corresponding homomorphism from
`FullTorusDefectQuotient` (`pinnedFullTorusDefectProjection_rootGenerator`).

- `pinnedFullTorusDefectProjection_comp`: the projection factors through the
  quotient map `FullSteinbergGroup.toTorusDefectQuotient`.
- `pinnedFullSteinbergProjection_comp_ofSteinberg`: composed with the quotient
  map `FullSteinbergGroup.ofSteinberg _ r` from the Steinberg group of either
  rank branch, it is the Library's `pinnedSteinbergProjection p M r`.
- `pinnedFullSteinbergProjection_torusWord`: a torus word \(h_\alpha(c)\) goes to
  the actual coroot \(\alpha^\vee\) of the pinning evaluated at \(c\), as in
  `pinnedSteinbergProjection_torusWord`; `pinnedFullTorusDefectProjection_torusWord`
  is the same statement for the torus-defect quotient.
- `pinnedFullSteinbergProjection_torusDefect`: every torus defect
  \(d_\alpha(c,d)\) goes to \(1\), because it is killed in the torus-defect
  quotient (`FullSteinbergGroup.torusDefect_mem_ker`).
- `ker_pinnedFullSteinbergProjection_of_injective`: if the projection from the
  torus-defect quotient is injective, the kernel of the projection from the
  full Steinberg group is the normal closure of the torus defects. The proof
  writes the kernel of the composite as the preimage of the trivial kernel and
  uses `FullSteinbergGroup.ker_toTorusDefectQuotient`.

## The torus action

`pinnedFullSteinbergTorusAction p` composes the Library's
`pinnedTorusRootCharacters p .atLeastTwo`, which evaluates the roots of the
pinning at a point \(t\) of the pinned torus, with
`FullSteinbergGroup.characterAction`; the compatibility conditions of the
branch at least two are the ones that `FullSteinbergGroup.characterAction`
requires. `pinnedFullTorusDefectTorusAction p` does the same on the
torus-defect quotient. `pinnedFullSteinbergTorusAction_rootGenerator` and
`pinnedFullTorusDefectTorusAction_rootGenerator` give
\(x_\alpha(s)\mapsto x_\alpha(\alpha(t)s)\).

`pinnedFullSteinbergProjection_torusAction` and
`pinnedFullTorusDefectProjection_torusAction` show that the projections
intertwine the action of \(t\) with conjugation by the image of \(t\) in
\(G(k)\): the two homomorphisms agree on root generators by the Library's
`pinnedSteinbergRoot_conj`, hence everywhere by `hom_ext`.
`toTorusDefectQuotient_pinnedFullSteinbergTorusAction` shows that the
quotient map intertwines the two actions. Finally,
`pinnedFullSteinbergTorusAction_eq_liftAut` shows that when
`pinnedFullSteinbergProjection p M` is a universal central extension
(`IsUniversalCentralExtension.{u}`), the action of \(t\) is the unique lift of
conjugation by \(t\).
