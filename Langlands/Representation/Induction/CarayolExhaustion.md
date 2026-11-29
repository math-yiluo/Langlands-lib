# Exhaustion and existence for compact induction from a type

Module: `Langlands.Representation.Induction.CarayolExhaustion`, namespace
`Langlands.Induction.Carayol`.

## Setting

`G` is a topological group and `H` an open subgroup. `J ≤ H` is a compact open subgroup, and
`ρ` is a smooth representation of `J` on a finite-dimensional complex space `W`. Two hypotheses
recur:

* `hnorm`: `H` normalizes `(J, ρ)`. Every `h ∈ H` normalizes `J`, and `ρ` is equivalent to its
  conjugate `j ↦ ρ(h j h⁻¹)` by a linear automorphism of `W`.
* `hint`: every element of `G` intertwining `ρ` with itself
  (`Langlands.BushnellKutzko.Intertwines ρ ρ x`) lies in `H`.

`TypeMaps hJH ρ Λ` is the space of `J`-maps `ρ → Λ|_J`, and `typeSum` is the sum map from a
direct sum of copies of `W`, indexed by these maps, to `Λ`. Both come from the module
`Langlands.Representation.Induction.CarayolSupport`. Compact induction is the Library's
`Langlands.Induction.compactInduced`.

The results complete the proof of Bushnell–Kutzko's induction theorem (C. J. Bushnell and
P. C. Kutzko, *The admissible dual of GL(N) via compact open subgroups* (1993), (6.2.2)). They
are stated for an abstract pair `(J, ρ)` satisfying `hnorm` and `hint`. In the source, an
irreducible `π` containing the type contains an irreducible representation `Λ` of `E^×J`
containing it, and `π ≅ c-Ind Λ` because `c-Ind Λ` is irreducible by H. Carayol,
*Représentations cuspidales du groupe linéaire*, Ann. Sci. ÉNS (4) 17 (1984), Proposition 1.5.
Here irreducibility is instead `isIrreducible_compactInduced` (module
`Langlands.Representation.Induction.CarayolIrreducible`), proved from a support criterion on the
type. The page of `Langlands.Representation.Induction.CarayolSupport` explains how that
criterion relates to Carayol's.

## Contents

### Lattice and averaging helpers

* `exists_isAtom_le`: a nonzero finite-dimensional subrepresentation contains an atom of the
  lattice of subrepresentations. The proof is strong induction on the dimension.
* `subrepInclusion X`, `subrepInclusion_injective`: the inclusion of a subrepresentation as an
  injective intertwiner.
* `ne_zero_of_ne_bot`: a nonzero subrepresentation has a nonzero vector.
* `average_eq_of_apply_eq`: let `i : β → τ` be an intertwiner with a linear left inverse `q`, and
  `P : α → τ` an intertwiner. If `P w = i y`, then the average of `q ∘ P` over `D ⧸ N` sends `w`
  to `y`. This is the Library's `Langlands.FiniteQuotientAveraging.average`: every term of the
  average equals `y`.

### Frobenius step

* `nonempty_compactInduced_equiv`: let `Λ` be an irreducible smooth representation of `H` with a
  nonzero `J`-map `φ₀ : ρ → Λ|_J` and surjective `typeSum`. Let `π` be an irreducible
  representation of `G` with a nonzero `H`-map `T : Λ → π|_H`. Then `c-Ind_H^G Λ ≅ π`.
  Proof: Frobenius reciprocity for open compact induction (`cosetSum`, module
  `Langlands.Representation.Induction.OpenAdjunction`) turns `T` into a `G`-map
  `C : c-Ind_H^G Λ → π`. `C` is nonzero, because `C` composed with the unit map is `T`. The
  source is irreducible (`isIrreducible_compactInduced`, module
  `Langlands.Representation.Induction.CarayolIrreducible`) and so is the target, so `C` is
  bijective (Mathlib's `Representation.IsIrreducible.bijective_or_eq_zero`).
* `exists_typeMap_of_equiv`: a nonzero `J`-map `ρ → Λ|_J` composed with an equivalence
  `Λ ≅ Λ'` is a nonzero `J`-map `ρ → Λ'|_J`.
* `inducing_of_equiv`: four properties of `Λ` are transported along an equivalence
  `Λ ≅ Λ'` of `H`-representations, possibly between different universes: smoothness,
  irreducibility, a nonzero `J`-map from `ρ`, and a nonzero `H`-map into `π|_H`.
* `nonempty_compactInduced_equiv_of_inducing`: the Frobenius step with these four properties as
  hypotheses. Surjectivity of `typeSum` follows from `hnorm` (`typeSum_surjective`).

### Exhaustion

* `typeSubrep hJH hnorm`: the range of `typeSum` for `π|_H`, i.e. the span of the images of all
  `J`-maps `ρ → π|_J`. It is an `H`-subrepresentation of `π|_H` by `hnorm`
  (`apply_mem_range_typeSum`).
* `exists_inducing_subrepresentation` (Bushnell–Kutzko (6.2.2)): let `π` be an admissible
  representation of `G` with a nonzero `J`-map `ρ → π|_J`. Then `π|_H` has a finite-dimensional
  subrepresentation `X` such that `X` is smooth and irreducible, `ρ → X|_J` has a nonzero
  `J`-map, and the inclusion `X → π|_H` is a nonzero `H`-map.

  Proof. Every vector of `S = typeSubrep` is fixed by the open subgroup `ker ρ` of `G`. By
  admissibility `S` is finite-dimensional, and it is nonzero because it contains the image of
  the given map. Let `X ≤ S` be an atom (`exists_isAtom_le`). `X` is irreducible by the Library's
  `FiniteIndexRestriction.isIrreducible_toRepresentation_of_isAtom` and smooth as a
  subrepresentation of the smooth `π|_H`. To find a nonzero `J`-map `ρ → X`, take a linear left
  inverse `q` of the inclusion `X → π` and a nonzero `x ∈ X`. Write `x` as `typeSum f` for some
  finitely supported `f`. Let `N` be the intersection of `ker ρ` with a common open fixer of `X`.
  The map `q ∘ typeSum` is `N`-equivariant, and its average `A` over the finite quotient
  `J ⧸ N` is a `J`-map with `A f = x` (`average_eq_of_apply_eq`). Since `f` is the sum of its
  singletons, some `w ↦ A(single ψ w)` is a nonzero `J`-map `ρ → X`.

### Existence

* `exists_irreducible_containing`: if `W` is nonzero, some irreducible smooth representation
  `C` of `G`, on a space in universe `max uG uW`, has a nonzero `J`-map `ρ → C|_J`.

  Proof. Choose an irreducible `J`-subrepresentation `X` of `ρ`, an atom of the lattice of
  subrepresentations. By the Library's `exists_irreducible_ambient_of_open_subgroup`, `X` embeds
  into the restriction of an irreducible smooth representation `C` of `G`. Averaging a linear
  left inverse of `X → W` over `J ⧸ ker ρ` gives a `J`-projection `A : ρ → X` that fixes `X`
  (`average_eq_of_apply_eq`). The composite of `A` with the embedding `X → C` is nonzero.
