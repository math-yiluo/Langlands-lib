# Occurrence of an irreducible admissible representation in a unitary representation

The module `Langlands.Representation.Unitary.FixedVectorOccurrence` (namespace
`Langlands.UnitaryOccurrence`) proves `exists_admissible_occurrence`, an abstract form of the
statement that an irreducible unitary representation contains an irreducible admissible
representation on smooth vectors. The group is assumed to have small compact open subgroups and
its irreducible smooth representations are assumed to be uniformly admissible.

## Main result

Let `Γ` be a topological group, `E` a nonzero complex Hilbert space and
`π₁ : Γ →* (E →L[ℂ] E)` with `⟪π₁ g x, π₁ g y⟫ = ⟪x, y⟫` and continuous orbit maps
`g ↦ π₁ g x`. Let `C` be a set of operators on `E`, closed under adjoints, each commuting with
every `π₁ g`, such that the only closed subspaces of `E` invariant under every `π₁ g` and every
`c ∈ C` are `⊥` and `⊤`. Assume:

- `h1`: every neighbourhood of `1` in `Γ` contains a compact open subgroup;
- `h2`: for every compact open subgroup `K` there is `c : ℕ` such that
  `Module.rank ℂ (fixedVectors σ K) ≤ c` for every smooth irreducible representation `σ` of `Γ`
  on a complex vector space in the universe of `E`;
- `h3`: every smooth irreducible representation of `Γ` on such a space is admissible
  (`Langlands.IsAdmissible`).

Then `exists_admissible_occurrence` gives a complex vector space `V` in the universe of `E`, a
representation `ρ` of `Γ` on `V` with `IsAdmissible ρ` and `ρ.IsIrreducible`, and a nonzero
linear map `j : V →ₗ[ℂ] E` with `j (ρ g x) = π₁ g (j x)`. In the proof, `V` is a subspace of
`E` and `j` is its inclusion.

## Auxiliary results

- `isIrreducible_quotient`: let `X` be a subrepresentation of `σ` other than `⊤` such that every
  subrepresentation containing `X` and some vector outside `X` is `⊤`. Then the quotient
  representation `X.quotient` (Mathlib's `Subrepresentation.quotient`) is irreducible.
  Subrepresentations of the quotient are pulled back to subrepresentations containing `X`.
- `isSmooth_toRepresentation_of_le`: a subrepresentation contained in the smooth vectors
  (Library `Langlands.smoothVectors`) is smooth. `isSmooth_quotient`: quotients of smooth
  representations are smooth.

### The Hecke module

Fix a subgroup `K` and let `E^K`, `P_K`, `heckeOp` and `heckeAlgebra` be as in
`Langlands.Representation.Unitary.FixedVectorOperatorAlgebra`.

- `compRep π₁ K` is the representation of `Γ` on linear maps `E^K → E`, with `g` acting by
  composition with `π₁ g`. `inclComp π₁ K a` is an operator `a` on `E^K` viewed as a map
  `E^K → E`.
- `heckeSpan π₁ K` (the *Hecke module*) is the subrepresentation of `compRep π₁ K` spanned by the
  maps `π₁ g ∘ b` with `g : Γ` and `b` in the Hecke algebra. `heckeIncl π₁ K` is the injective
  linear map `b ↦ inclComp π₁ K b` from the Hecke algebra into it (`heckeIncl_injective`).
- For `K` open, the Hecke module consists of smooth vectors (`heckeSpan_le_smoothVectors`):
  `inclComp π₁ K b` is fixed by `K` (`compRep_inclComp_of_mem`).
- For `K` compact open, the average over `K` of an element `f` of the Hecke module is `P_K ∘ f`
  (`averageMap_heckeSpan_apply`, from `map_averageMap`). In particular the average of
  `π₁ g ∘ a` is `inclComp (heckeOp g * a)` (`averageMap_translate`), and every average comes
  from the Hecke algebra (`exists_averageMap_eq`).
- `rank_quotient_le` (**irreducible quotients of the Hecke module**): for `K` compact open and a
  maximal left ideal `𝔪` of the Hecke algebra, there is a smooth irreducible representation `σ`
  of `Γ`, in the universe of `E`, with
  `Module.rank ℂ (heckeAlgebra π₁ K ⧸ 𝔪) ≤ Module.rank ℂ (fixedVectors σ K)`. Proof: let `Av`
  be the average over `K` on the Hecke module `U` and `L` the image of `𝔪` in `U`. The set
  `X = {f ∈ U : Av (g · f) ∈ L for all g}` is a subrepresentation, and for `b` in the Hecke
  algebra, `inclComp b ∈ X` if and only if `b ∈ 𝔪`. So `X ≠ ⊤` (it does not contain
  `inclComp 1`). Let `Z ⊇ X` be a subrepresentation containing some `z ∉ X`. Then
  `Av (g · z) = inclComp b` for some `g` and some `b ∉ 𝔪`, and this element lies in `Z`. The
  set of `a` with `inclComp a ∈ Z` is closed under left multiplication by the Hecke algebra:
  `inclComp (heckeOp g * a)` is the average of `g · inclComp a`, and `Z` is closed under
  averaging (`Langlands.Jacquet.FixedVectorSplitting.averageMap_mem`) and under every `heckeOp g`, so by `heckeAlgebra_le` under the
  whole Hecke algebra. By maximality of `𝔪`, `y b + i = 1` for some `y` and some `i ∈ 𝔪`, so
  `inclComp 1 ∈ Z`. Then every generator `π₁ g ∘ c` lies in `Z`, so `Z = ⊤`. By
  `isIrreducible_quotient` and `isSmooth_quotient`, `σ = U ⧸ X` is smooth and irreducible. The
  map `b ↦ [inclComp b]` from the Hecke algebra to the `K`-fixed vectors of `U ⧸ X` has kernel
  `𝔪`, which gives the rank inequality.
- `proj_mem_of_le_smoothVectors`: if a subrepresentation `Y` of `toRep π₁` consists of smooth
  vectors, then `P_K` maps `Y` into `Y`, because on `Y` it is the average over `K`
  (`map_averageMap` for the inclusion of `Y`).

## Proof of the main result

1. By `exists_fixedSpace_ne_bot` (with `h1`) there is a compact open subgroup `K` with
   `E^K ≠ ⊥`. Let `N` be the bound of `h2` for `K`.
2. Every maximal left ideal `𝔪` of the Hecke algebra has `rank (heckeAlgebra ⧸ 𝔪) ≤ N`, by
   `rank_quotient_le` and `h2`.
3. On the nonzero Hilbert space `E^K`, the compressions of `C` commute with the Hecke algebra
   (`cornerOp_mul_comm`), and the Hecke algebra and these compressions leave invariant no closed
   subspace other than `⊥` and `⊤` (`eq_bot_or_eq_top_of_invariant`).
   `Langlands.OperatorAlgebra.exists_finiteDimensional_invariant` gives a nonzero
   finite-dimensional subspace of `E^K` invariant under the Hecke algebra. Let `M₁` be such a
   subspace of minimal dimension (`Nat.find`).
4. Let `V` be the span of the vectors `π₁ g m` with `m ∈ M₁`. It is a subrepresentation of
   `toRep π₁`, it is nonzero, and it consists of smooth vectors (`m` is fixed by `K`). `P_K`
   maps `V` into `M₁`, since `P_K (π₁ g m) = heckeOp g m`. For nonzero `y ∈ V` some
   `P_K (π₁ h y)` is nonzero: otherwise `y` is orthogonal to every `π₁ g m`, hence to `V`, so
   `y = 0`.
5. `V` is irreducible. Let `Y ≠ ⊥` be a subrepresentation of `V` and `u ∈ Y` nonzero. Choose
   `h` with `w = P_K (π₁ h u) ≠ 0`. Then `w ∈ Y` (`proj_mem_of_le_smoothVectors`) and
   `w ∈ M₁`. The subspace `M₁ ∩ Y` of `E^K` is invariant under the Hecke algebra (by
   `heckeAlgebra_le`, since `heckeOp g` preserves `M₁` and `P_K` preserves `Y`) and is
   nonzero, so it equals `M₁` by minimality. So `M₁ ⊆ Y`, hence `V ⊆ Y` and `Y = V`.
6. `V` is smooth and irreducible, hence admissible by `h3`. Take `ρ` the action on `V` and `j`
   the inclusion `V → E`, which is nonzero because `V ≠ ⊥` and intertwines by definition.

## Provenance

The module is internal to the Library. That uniform admissibility implies the admissibility of
irreducible unitary representations goes back to J. N. Bernstein, *All reductive p-adic groups
are tame*, Funct. Anal. Appl. 8 (1974). The argument here is elementary: Hecke operators on
`K`-fixed vectors, the Hecke module `U` whose irreducible quotients bound the simple modules of
the Hecke algebra, and the operator-algebra result
`Langlands.OperatorAlgebra.exists_finiteDimensional_invariant`.
