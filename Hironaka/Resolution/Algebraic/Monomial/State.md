# The monomial state: Kollár's Step 3 as a combinatorial object

Module `Hironaka.Resolution.Algebraic.Monomial.State`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`MonomialState` is the data of the monomial procedure of [Kol07, 111, Step 3] in combinatorial form: a dimension bound n, a mark m ≥ 1, components below `nextComp`, each with a label below `nextLabel` and an exponent `a`, and a nerve of nonempty faces (finite sets of components). The nerve is closed under nonempty subsets, its faces have at most n elements and injective labels. `total T` is the sum of the exponents of T and `labelTuple T` the increasing list of its labels.

## Main definitions and results

- `faces r`, `maxTotal r`, `numMax r` and `measure r = toLex (maxTotal r, numMax r)`: Kollár's pair (m_r, n_r), counted over faces of components. `Star s` says that every face of size s has total below m; `star_zero` and `star_of_lt` (s > n) hold vacuously.
- `choice r`: the faces of size r of total ≥ m whose total is maximal among those, and whose label tuple is lexicographically smallest among these maximizers; all faces with the winning total and tuple are taken. `mem_choice` characterizes it; `choice_eq_empty_iff`: it is empty iff `Star r`.
- `blowUpNerve N S c` and `blowUp S`, defined for any finset S of faces: the old faces containing no face of S, together with the faces `insert (c P) T₁` for P ∈ S, where T₁ is empty or a face, T₁ ∪ P is a face, and T₁ contains no face of S. The new components `newComp S P = nextComp + rank S P` are numbered by the lexicographic rank of the sorted component lists; all carry the new label `nextLabel`, and the one of P has exponent `total P − m` (`blowUp_a_newComp`, truncated subtraction). Old labels and exponents are kept.
- `IsCenter S`: S consists of faces with one common label set; `isCenter_choice`. By injectivity of labels, two faces of a centre inside one face coincide (`eq_of_isCenter_of_subset`), so for a centre the condition on T₁ is just P ⊄ T₁ (`mem_blowUp_nerve`).
- `Valid` and `ofValid`: the invariants as a decidable predicate, to build concrete states by `decide`; `valid_self`.

## Watch for

Kollár has one exponent per divisor Eʲ and blows up the whole intersection. Here every component has its own exponent and a centre is a set of faces with a common label tuple, each giving its own new component; with one component per label the two agree. That the nerve rule is the total transform under the blow-up is proved elsewhere, not here.

## References

[Kol07, 111, Step 3].

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Monomial/State.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
