# Length two of a reducible two-block induction on a cover

Module `Langlands.Covering.KazhdanPatterson.CoverTwoBlockLengthTwo`.

The first part is generic. Let `G` be a topological group, and let `J i`, for `i` in a finite type, be exact functors from smooth representations of `G` to smooth representations of groups `H i` (`Derivative.Mirabolic.MapsShortExactIntertwiners`). The published `dependentFamilyLength J π` is the sum over `i` of the lengths of `(J i).obj π`. It is strictly monotone on the subrepresentations of `π` when the family detects the irreducible subquotients of `π` and the total length of `π` is finite (the published `dependentFamilyLength_subrepresentation_lt` takes lengths in `ℕ∞` and requires this finiteness).

The second part concerns a central two-cocycle `σ` on `GL_{s+1}(F)` with values in the `n`-th roots of unity, with `(n : F) ≠ 0` and an open local splitting `D`. The notation `M̃_I`, `i(ρ)`, `r_b`, `z_b`, `χ_α`, `E_A` and `E_B` is that of `CoverTwoBlockStrictConstituent`.

## Declarations

- `Aubert.General.RepresentedParabolic.subrepresentation_isIrreducible_of_isAtom`: an atom of the lattice of invariant subspaces of a smooth representation is irreducible as a representation.
- `Aubert.General.RepresentedParabolic.isIrreducible_subrepresentation_quotient_of_dependentFamilyLength_le_two`, **length two**: suppose that a finite family of exact functors detects every irreducible subquotient of `π`, that is, each such subquotient has a nonzero image under some `J i`. Suppose also that `dependentFamilyLength J π ≤ 2`. Then for every invariant subspace `S` with `S ≠ ⊥` and `S ≠ ⊤`, both `S` and `π / S` are irreducible.
- `nontrivial_kpLeviInduction`: normalized induction `kpLeviInduction σ D hn hIK` between covered standard Levis takes nonzero representations to nonzero representations.
- `exists_nontrivial_maximalJacquet_of_isSubquotient`, **detection by the maximal Jacquet modules**: every irreducible subquotient `Z` of `i(ρ)`, `ρ` a representation of `M̃_I`, `I = univ.erase a`, has a nonzero Jacquet module `r_b Z` for some simple root `b`.
- `maximalJacquetLength_le_two`, **the total maximal Jacquet length is at most two**: under the hypotheses of `exists_jacquet_piece_values`, `dependentFamilyLength (fun b => r_b) i(ρ) ≤ 2`. These hypotheses are: `ρ` irreducible and cuspidal with central character `ω`, the twist by `χ_α` with a unitary central character, `ϖ ^ n ≠ 1`, and `E_A ≠ E_B`.
- `isIrreducible_subrepresentation_quotient_kpTwoBlock`, **both constituents of a reducible two-block induction are irreducible**: under the same hypotheses, every invariant subspace `S` of `i(ρ)` with `S ≠ ⊥` and `S ≠ ⊤`, and the quotient by it, are irreducible.

## Proofs

For the atom lemma, the order isomorphism `Subrepresentation.subrepresentationSubmoduleOrderIso` identifies `S` with a submodule over the group algebra. An atom there is a simple module (`isSimpleModule_iff_isAtom`), and simple modules correspond to irreducible representations (`Representation.irreducible_iff_isSimpleModule_asModule`).

For the length-two lemma, put `μ S` for the total length of the subrepresentation `S`. It is finite, and strictly monotone by the published `dependentFamilyLength_subrepresentation_lt`, with `μ ⊥ = 0` and `μ ⊤ ≤ 2`. So `0 < μ S < 2` forces `μ S = 1`. Then `S` is an atom, since a smaller nonzero subrepresentation would have length strictly between `0` and `1`, and it is a coatom by the same argument above `S`. The quotient by a coatom is irreducible (`SmoothRep.RenardIrreducibleExistence.quotient_isIrreducible_of_isCoatom`).

`nontrivial_kpLeviInduction` is `Aubert.General.nontrivial_normalizedInduction` for the semidirect decomposition `kpStandard_isSemidirectDecomposition_of_subset`.

For the detection lemma, suppose that all `r_b Z` vanish. Every proper subset `J` of `univ` lies in some `univ.erase b`. The transitivity of Jacquet functors (`kpLeviParabolicStages`) writes the Jacquet functor along `J` as `r_b` followed by an exact Jacquet functor, so all proper Jacquet modules of `Z` vanish and `Z` is cuspidal. The published `not_isSubquotient_kpLeviInduction` excludes irreducible cuspidal subquotients of a proper induction.

For `maximalJacquetLength_le_two`, the filtration of `exists_jacquet_piece_values` gives `r_b i(ρ)` length equal to the number of pieces with a nonzero scalar (`repLength_eq_sum_of_filtration`, `repLength_eq_one_iff`, `repLength_eq_zero_iff`). Consider the map that sends a piece with nonzero scalar `d` to the truth value of `‖d‖ * E_A = 1`. It is injective on all such pieces over all `b`. If two pieces share the value true, both lie at `b = a` and are equal by the uniqueness clause of `exists_jacquet_piece_values`. If both have the value false, they satisfy `‖d‖ * E_B = 1`, lie at the same `b` with `b + 1 = s - a`, and are equal by uniqueness. So there are at most two such pieces.

The final theorem combines the three previous results with the exactness of the Jacquet functors (`kpLeviJacquet_mapsShortExactIntertwiners`).

## Sources

Renard, *Représentations des groupes réductifs p-adiques* (French version of 9 July 2026), proof of Theorem VII.1.3, printed pp. 224–225. There Theorem VI.5.4 bounds the length of `i(ρ)` by two, and a reducible `i(ρ)` is written as an extension `0 → π₁ → π → π₂ → 0` of irreducible representations. Kaplan, Lapid and Zou, *Classification of irreducible representations of metaplectic covers of the general linear group over a non-archimedean local field*, Proposition 6.10, printed p. 1081, apply Renard's VII.1.3 to the covers of `GL_r`.

The module obtains the length bound on the cover by counting the pieces of the geometric-lemma filtrations of the maximal Jacquet modules, and the irreducibility of the two constituents from the published length-two matching of `DependentFamilyLengthTwoMatching`.
