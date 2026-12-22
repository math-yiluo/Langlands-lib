# Cancelling a common block under simultaneous conjugacy: proof

`Langlands.Endoscopy.Parameter.simConjCancel` proves
`Langlands.Endoscopy.Parameter.SimConjCancelStatement` (module
`Langlands.Endoscopy.Parameter.SimConjCancel`): if the block sums
`t ↦ fromBlocks (A t) 0 0 (Q t)` and `t ↦ fromBlocks (B t) 0 0 (Q t)` are simultaneously
conjugate (`SimConj`), then so are `A` and `B`. It is proved for all universes `x` of the
indexing type and `v` of the index types.

The proof reads a family of matrices as a module over the free algebra `ℂ⟨X⟩` and proves the
cancellation `V × U ≅ W × U ⟹ V ≅ W` for modules of finite dimension over a field. It does
not use the full Krull–Schmidt theorem. It cancels one summand with no nontrivial direct sum
decomposition at a time, by the exchange argument in the proof of the Krull–Schmidt theorem
(P. Etingof et al., *Introduction to Representation Theory*, Theorem 3.8.1 and Lemma 3.8.2,
pp. 51–52), and inducts on the dimension of the common summand. The auxiliary results are in
the namespace `Langlands.Endoscopy.Parameter.SimConjCancel`.

## Cancellation for modules of finite dimension

Fix a field `K` and a `K`-algebra `R`. The modules below are `R`-modules of finite dimension
over `K`, with compatible scalar actions (`IsScalarTower K R _`). They are Noetherian and
Artinian over `R`, since every `R`-submodule is a `K`-subspace.

**Fitting's lemma** (`isUnit_or_isNilpotent`). Let `I` be a Noetherian and Artinian
`R`-module such that in every decomposition `I = p ⊕ q` into complementary submodules one of
`p`, `q` is zero. Then every endomorphism `f` of `I` is invertible or nilpotent. By
`LinearMap.eventually_isCompl_ker_pow_range_pow`, for some `n ≥ 1` the submodules `ker fⁿ` and
`range fⁿ` are complements. If `ker fⁿ = 0`, then `fⁿ` is injective, so `f` is injective, and
an injective endomorphism of an Artinian module is bijective. If `range fⁿ = 0`, then
`fⁿ = 0`. This is Lemma 3.8.2(i) of Etingof et al. Their proof uses eigenvalues over an
algebraically closed field; the argument here works over any field (their Problem 3.8.3).

**Cancelling one summand** (`cancel_indec`). Let `I` be as in Fitting's lemma and let
`φ : V × I ≃ W × I` be an isomorphism. Write `α : I → I` and `β : V → I` for the components of
`φ` landing in the second factor, and `α' : I → I`, `γ' : I → V` for the components of `φ⁻¹`
starting from the second factor. The identity `φ ∘ φ⁻¹ = 1` on `I` gives `α α' + β γ' = 1`.

1. There is `y : I → V` such that `α + β y` is invertible. If `α α'` is invertible, then `α`
   is surjective, hence bijective because `I` is Noetherian, and `y = 0` works. Otherwise
   `α α'` is nilpotent by Fitting's lemma, so `β γ' = 1 - α α'` is invertible with inverse `g⁻¹`,
   say. Then `y = γ' g⁻¹ (1 - α)` gives `α + β y = α + (1 - α) = 1`.
2. Let `u = α + β y` and `j = u⁻¹ β : V → I`. Define `s : V → W` as the first component of
   `v ↦ φ((v, 0) - (y (j v), j v))`. This is the Schur complement of the invertible corner `u`.
   The second component of `φ((v, 0) - (y (j v), j v))` is `β v - u (j v) = 0`. So if `s v = 0`,
   then `φ((v, 0) - (y (j v), j v)) = 0`. Hence `j v = 0`, and then `v = y (j v) = 0`. Thus `s` is
   an injective `R`-linear map.
3. Comparing `K`-dimensions on the two sides of `φ` gives `dim V = dim W`. So `s` is bijective
   and `V ≃ W`.

Etingof et al. reach an invertible component through Lemma 3.8.2(ii), on sums of several
nilpotent endomorphisms. Here a two-term decomposition `α α' + β γ' = 1` is enough, and the
correction `y` makes the corner itself invertible.

**Cancellation** (`cancel`). If `φ : V × U ≃ W × U`, then `V ≃ W`. The proof is by strong
induction on `dim_K U`. If `U` has no decomposition into two nonzero complementary
submodules, apply `cancel_indec`. Otherwise `U = p ⊕ q` with `p` and `q` nonzero, so both have
smaller dimension. Write `V × U ≅ (V × p) × q` and `W × U ≅ (W × p) × q` with
`Submodule.prodEquivOfIsCompl` and `LinearEquiv.prodAssoc`. The induction hypothesis for `q`
gives `V × p ≅ W × p`, and the induction hypothesis for `p` then gives `V ≅ W`. The case
`U = 0` falls under `cancel_indec`.

## Families of matrices as modules over the free algebra

For `A : X → Matrix m m ℂ`, `FamilyModule A` is the coordinate space `m → ℂ` as a module over
`FreeAlgebra ℂ X`, the generator `t` acting by `A t`. The action is given by the algebra map
`FamilyModule.action A = FreeAlgebra.lift ℂ (fun t => (A t).mulVecLin)`.
`FamilyModule.finrank_eq` gives its complex dimension `Fintype.card m`.

- `map_smul_of_ι` and `liftEquiv`: a complex linear map, or linear equivalence, that commutes
  with the action of every generator `FreeAlgebra.ι ℂ t` commutes with the whole free algebra.
  The proof is by `FreeAlgebra.induction`.
- `nonempty_equiv_of_simConj`: if `SimConj A B` with bijection `e : n ≃ m` and invertible
  `P`, then `w ↦ (P *ᵥ w) ∘ e` is a complex linear equivalence `ℂ^m ≃ ℂ^n` intertwining `A t`
  with `B t`. So `FamilyModule A ≅ FamilyModule B` over `ℂ⟨X⟩`.
- `blockEquiv`: `FamilyModule (fun t => fromBlocks (A t) 0 0 (Q t))` is isomorphic to
  `FamilyModule A × FamilyModule Q`, via `LinearEquiv.sumArrowLequivProdArrow` and
  `Matrix.fromBlocks_mulVec`.
- `simConj_of_equiv`: an isomorphism `FamilyModule A ≅ FamilyModule A'` of families on the same
  index type `m` gives `SimConj A A'`, with the identity bijection and the matrix
  `LinearMap.toMatrix'` of the underlying complex linear equivalence.

## The theorem

Given `SimConj (fun t => fromBlocks (A t) 0 0 (Q t)) (fun t => fromBlocks (B t) 0 0 (Q t))`,
`nonempty_equiv_of_simConj` and `blockEquiv` give an isomorphism
`FamilyModule A × FamilyModule Q ≅ FamilyModule B × FamilyModule Q` over `ℂ⟨X⟩`. Then `cancel`,
with `K = ℂ` and `R = FreeAlgebra ℂ X`, gives `f : FamilyModule A ≅ FamilyModule B`. Comparing
dimensions gives `Fintype.card n = Fintype.card m`, hence a bijection `e : n ≃ m`.
`SimConj.of_reindex e B` relates `t ↦ reindex e e (B t)` to `B`. Through
`nonempty_equiv_of_simConj` it also identifies their modules. So `FamilyModule A` is isomorphic
to the module of `t ↦ reindex e e (B t)`, a family on the index type `m`. Then
`simConj_of_equiv` gives `SimConj A (fun t => reindex e e (B t))`, and `SimConj.trans` with
`SimConj.of_reindex e B` gives `SimConj A B`.

The proof uses only the axioms `propext`, `Classical.choice` and `Quot.sound`.
