# An invariant chamber and a universe-`u` copy of the based datum

This module supplies the combinatorial input for building the quasi-split group of
`Langlands.Endoscopy.Weighted.LocalModelStatement` as a twist of a split group by pinned
automorphisms. All declarations live in `Langlands.Endoscopy.Weighted.LocalModel`.

Throughout, `D : BasedDatum` is a based root datum, `σ : Γ →* D.datum.Aut` an action of a
group `Γ`, and `M : Set D.I` a set of roots.

## An invariant regular functional

**`exists_regular_direction`.** Let `h : LeviDirections σ M`, giving an invariant functional
`z` on `D.X` whose zero roots are exactly `M`, and an invariant functional `y` that is
nonzero on the roots of `M`. Then there are invariant functionals `z` and `l` such that a
root `i` lies in `M` iff `z(root i) = 0`, `l(root i) ≠ 0` for every root, and on every root
with `z(root i) ≠ 0` the signs of `l` and `z` agree.

*Proof.* Keep `z` and put `l = n • z + y` with `n = 1 + Σ_i |y(root i)|`. Invariance is
linear. If `z(root i) = 0`, then `i ∈ M` and `l(root i) = y(root i) ≠ 0`. If
`z(root i) ≠ 0`, then `|z(root i)| ≥ 1` and `|y(root i)| < n`, so `l(root i)` is nonzero with
the sign of `z(root i)` (`nlinarith`).

**`exists_invariant_base`.** Let `l : D.X →ₗ[ℤ] ℤ` be invariant and nonzero on every root.
Then there is a base `B` of `D.datum` whose positive roots are exactly the roots where `l` is
positive, and `σ g ∈ basedAutomorphisms D.datum B` for every `g`.

*Proof.* The perfect pairing identifies `l` with a cocharacter `f` that is nonzero on every
root. `RootDatumCoweightFace.exists_base_support` gives a base whose support is the set of
`f`-simple roots (`baseOf`). Simple roots are `l`-positive (`baseOf_subset_pos`); by
induction over sums of simple roots (`IsPos.induction_on_add`), every `B`-positive root is
`l`-positive. A root that is not `B`-positive has `B`-positive negative, so it is
`l`-negative. For the second claim, `σ g` maps roots to roots compatibly with its weight map
(`root_weightMap_apply`) and preserves `l`, hence preserves positivity for `l`.
`RootDatumBasedCorrection.mem_baseOf_iff` then shows it preserves the simple roots, which is
membership in `basedAutomorphisms`.

## Transport of root pairings

**`mapEquiv`.** For a root pairing `P` indexed by `I` and bijections `I ≃ I₂`, `M ≃ₗ M₂`,
`N ≃ₗ N₂`, the transported pairing `P.map` is equivalent to `P` by a
`RootPairing.Equiv` whose index, weight and coweight maps are the given bijections.

**`isReduced_map`.** The transported pairing is reduced when `P` is.

Both are direct unfoldings of Mathlib's `RootPairing.map`.

## The copy in one universe

The split group `Langlands.Ngo.splitGroup` takes a `BasedDatum.{u,u,u}`. For an arbitrary
`D` the module makes such a copy:

* `CopyI D = ULift (Fin (Nat.card D.I))`, `CopyX D = ULift (Fin (rank D.X) → ℤ)` and
  `CopyY D = ULift (Fin (rank D.Y) → ℤ)`, with the bijection `indexCopy` (from
  `Finite.equivFin`) and the lattice isomorphisms `weightCopy`, `coweightCopy` (coordinates
  in the basis `Module.finBasis ℤ`, followed by `ULift.moduleEquiv`).
* `copyDatum D` is `D.datum` transported along these maps; `copyEquiv D` is the equivalence
  from `mapEquiv`.
* `copy D B : BasedDatum.{u,u,u}` has datum `copyDatum D`, the base `B` transported along
  `copyEquiv`, and reducedness from `isReduced_map`. `toCopy D B` is the equivalence
  `D.datum ≃ (copy D B).datum`.

## Transport of automorphisms

For an equivalence `e : RootPairing.Equiv P P'` of root pairings in arbitrary universes:

* `equiv_ext_of_weightMap`: two equivalences with the same weight map are equal. The index
  map is determined by the roots (injectivity of `P'.root`) and the coweight map by the
  pairing (perfectness).
* `transportAut e : P.Aut →* P'.Aut` sends `x` to `e ∘ x ∘ e⁻¹` (composition of
  `RootPairing.Equiv`s); the homomorphism laws follow from `equiv_ext_of_weightMap`. Mathlib's `RootPairing.Equiv` conjugation needs the two pairings in
  one universe, which is why this version is written out.
* `transportAut_weightEquiv` and `transportAut_indexEquiv` compute the weight and index maps
  of the transport.
* `transportAut_mem`: if `x` preserves the support of a base `B` of `P`, then
  `transportAut e x` preserves the support of the transported base.

## The action on the copy

**`copyAction σ B hB`.** Given a base `B` with `σ g ∈ basedAutomorphisms D.datum B` for all
`g`, this is the homomorphism
`Γ →* basedAutomorphisms (copy D B).datum (copy D B).base` obtained by composing `σ` with
`transportAut (toCopy D B)`; it lands in the based automorphisms by `transportAut_mem`.

**`copyAction_weightEquiv`.** Its weight map at `g` sends `(toCopy D B).weightEquiv x` to
`(toCopy D B).weightEquiv ((σ g).weightEquiv x)`.

## Provenance

The construction of a base from a regular functional is the standard description of Weyl
chambers (Bourbaki, *Groupes et algèbres de Lie*, Ch. VI, §1, no. 5–7). The transport and
the universe copy are bookkeeping for the formalization and have no counterpart in the
literature.
