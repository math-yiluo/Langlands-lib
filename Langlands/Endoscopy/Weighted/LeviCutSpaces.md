# Fixed real flats of rational Levi cuts

The Levi sums in C. Halleck-Dubé, *The weighted fundamental lemma for
non-split groups*, arXiv:2611.26750v1, §§16–17, use the relative spaces of
the split centres. This module derives the fixed-flat model of the indexing
spaces from the integral directions of `LeviDirections`.

`InvariantCut σ R` means that an invariant integral linear form on the
character lattice vanishes on precisely the roots indexed by `R`. It is
the first condition in `LeviDirections`. The perfect pairing represents
the form by a cocharacter. Invariance preserves the zero roots, so this
also gives `IsLevi`. In any real frame `e`, `InvariantCut.exists_vector`
realizes the cocharacter as a vector in `fixedFlat e σ R`. Evaluation on
the rationalized lattice is the original integral form cast into the reals.
The invariance extends to the whole rational character space by linearity.

Consequently `fixedFlat e σ R ≤ fixedFlat e σ T` is equivalent to `T ⊆ R`
for every `T` when `R` is an invariant cut. Indeed, each root of `T` must
vanish on that particular vector. The converse follows from the defining
equations of the flats.

`RootInduction.Cuts.spaces` uses this equivalence to supply the antitone,
injective family of flats required by `LeviSpaces` for any injectively
indexed family of invariant cuts. `centers_spaces` applies `centers_fixed`
for finite monodromy, an invariant metric, Levi directions at the bottom
and the chamber condition for the induction.
