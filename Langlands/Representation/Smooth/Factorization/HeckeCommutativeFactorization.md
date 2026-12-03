# Factorization of a representation of a product through a commutative Hecke algebra

The module `Langlands.Representation.Smooth.Factorization.HeckeCommutativeFactorization`
(namespace `Langlands.HeckeFactorization`) proves a factorization theorem over a field that
need not be algebraically closed.

## Main theorem

`exists_equiv_tprod`. Let `K` be a field, `k` an algebraically closed field of
characteristic zero with an algebra map `K → k`, `G₁` a topological group, `G₂` a group with
a topology, and `ρ` a representation of `G₁ × G₂` on a `K`-vector space `V`. Assume:

- `ρ` is admissible (`Langlands.IsAdmissible`): smooth, with finite-dimensional fixed vectors
  for every open subgroup;
- the extension of scalars `k ⊗_K ρ` (`extendScalars`, the composite of `ρ` with
  `Module.End.baseChangeHom K k V`) is irreducible (`Representation.IsIrreducible`);
- `L` is a compact open subgroup of `G₁` (`CompactOpenLevel G₁`) whose fixed vectors in the
  restriction of `ρ` to `G₁ × 1` are nonzero;
- the Hecke algebra `LevelHecke.LevelHeckeAlgebra k L.subgroup` (`k[G₁/L]^L` with convolution)
  is commutative.

Then there are a smooth representation `π₁` of `G₁` (`SmoothRep K G₁`) and a representation
`π₂` of `G₂` (`Rep K G₂`) over `K` with `ρ ≅ π₁ ⊠ π₂`, that is, an equivalence of `ρ` with
`Representation.tprod (π₁ ∘ fst) (π₂ ∘ snd)`. All types are in `Type`.

The factors are explicit: `π₂` is the representation `τ` of `G₂` on the vectors
`W = V^{L × 1}` fixed by `L × 1` (`secondRep`), and `π₁` is the representation of `G₁` on
`Hom_{G₂}(τ, ρ|_{G₂})` by composition with `ρ(g, 1)` (`firstRep`).

## Source

The argument adapts the irreducibility criterion and its corollary on printed p. 179 and
the restricted product factorization in Theorem 2 on printed p. 181 of D. Flath,
*Decomposition of representations into tensor products* (1979), Proc. Sympos. Pure Math. 33,
part 1 (`flath-1979-tensor-products`). The corollary bounds the dimension of level fixed
vectors by one when the Hecke algebra is commutative. The theorem uses commutativity of the
Hecke algebras at the specified local levels for the factorization. The Lean proof uses the
level Hecke algebra of `G₁` over `k`, absolute irreducibility, and a `K`-linear retraction
`k → K` to descend irreducibility and scalar endomorphisms of `W` to `K`.

## The Lean proof

The proof has five sections.

**Generalities.** `apply_pair` writes `ρ(g₁, g₂) = ρ(g₁, 1) ρ(1, g₂)`; `apply_comm` says the
two factors commute; `isSmooth_comp` transports smoothness along a continuous homomorphism;
`exists_eigenvector_of_mapsTo` gives an eigenvector of an endomorphism in a nonzero
finite-dimensional stable subspace over an algebraically closed field.

**Extension of scalars.** `fixedVectors_extendScalars` proves
`(k ⊗_K V)^H = k ⊗_K V^H` for every subgroup `H`. The action on `k ⊗_K V` is
`1 ⊗ ρ(g)`, so the coordinates of a fixed tensor in a `K`-basis of `k` are fixed.
The extension of scalars preserves smoothness by intersecting open stabilizers in a
finite tensor sum (`isSmooth_extendScalars`). Together these facts give admissibility
after extension of scalars (`isAdmissible_extendScalars`).
`exists_retraction` gives a `K`-linear `l : k → K` with `l(1) = 1`, and `descent l` is the
map `a ⊗ v ↦ l(a) v`, which sends `k ⊗_K S` into `S` for every subspace `S` (`descent_mem`).
`baseChange_ne_bot` and `baseChange_stable` extend nonzero and stable subspaces. With these,
`eq_top_of_extendScalars` proves that absolute irreducibility implies irreducibility over `K`.

**Over the algebraically closed field.** Let `σ` be a smooth, irreducible representation of
`G₁ × G₂` over `k`, and `W = V^{L × 1}` (`firstFixed`).

- `average` is the projection onto `W` given by the Library's `averageMap` over the compact
  open subgroup `L` (characteristic zero is used here). `heckeExt h` extends the action of
  `h ∈ k[G₁/L]^L` on `W` (the Library's `heckeAct`) to all of `V` by first averaging.
  `heckeExt_second` says Hecke operators commute with the second factor.
- `average_first` is the averaging lemma: for `v ∈ W`, `average(σ(g, 1) v)` is the double
  coset operator `[L g L]` applied to `v`, divided by the number of cosets in `L g L / L`.
- `firstFixed_le_of_stable`: a nonzero subspace `S ⊆ W` stable under `G₂` and the Hecke
  algebra is all of `W`. Proof: the subspace `T = {v | average(σ(g) v) ∈ S for all g}` is
  `σ`-stable and contains `S` by the averaging lemma, so `T = V` by irreducibility; for
  `v ∈ W`, `v = average(σ(1) v) ∈ S`.
- `exists_heckeExt_eq_smul`: each Hecke operator acts on `W` by a scalar. Choose a nonzero
  `x₀ ∈ W` and, by smoothness, an open subgroup `O₂` of `G₂` fixing it
  (`exists_secondFixed`). The space `V^{L × O₂}` is finite dimensional by admissibility, nonzero
  (`prodFixed_ne_bot`), and stable under the Hecke operator, so it contains an eigenvector with
  eigenvalue `c`. The eigenspace of `c` in `W` is stable under `G₂` and, by commutativity, under
  the Hecke algebra, so it is all of `W`.
- Consequently `firstFixed_le_of_second_stable`: `W` is irreducible under `G₂` alone; and
  `exists_eq_smul_of_commute`: by the same eigenvector argument, an endomorphism of `V`
  preserving `W` and commuting there with `G₂` is a scalar on `W`.

**The two factors over `K`.** `secondRep` is `τ` and `firstRep` is `π₁` as above.
`evalHom_tprod` shows that the evaluation map `Hom_{G₂}(τ, ρ) ⊗ W → V` (the Library's
`Langlands.CommutingFamily.evalHom`) intertwines `π₁ ⊠ τ` with `ρ`. `isSmooth_firstRep`:
if `τ` is irreducible, an intertwiner is determined by its value at one nonzero vector, so
`π₁` is smooth. `isIrreducible_secondRep` and `intertwiningMap_eq_smul` turn the subspace
statements into Mathlib's irreducibility and Schur scalars. `nonempty_equiv_tprod`: if `τ` is
irreducible with scalar endomorphisms and `ρ` is irreducible, evaluation is injective by the
Library's `Langlands.CommutingFamily.evalHom_injective` and surjective because its range is a
nonzero stable subspace (it contains `W` through the inclusion `inclusion`); so it is an
equivalence of representations.

**Descent.** With `σ = k ⊗_K ρ` (`firstFixed_extendScalars`: its `L × 1`-fixed vectors are
`k ⊗_K W`):

- `firstFixed_le_descent`: a nonzero `G₂`-stable `S ⊆ W` over `K` extends to `k ⊗_K S`, which
  is all of `k ⊗_K W`; applying `descent l` to `1 ⊗ w` gives `w ∈ S`.
- `exists_eq_smul_descent`: a `K`-linear `φ : W → W` commuting with `G₂` extends to `V`
  (`LinearMap.exists_extend`) and then to `k ⊗_K V`; it acts on `k ⊗_K W` by a scalar `c ∈ k`,
  and applying `descent l` to `1 ⊗ φ(w) = c ⊗ w` shows that `φ` is multiplication by `l(c)`.

`exists_equiv_tprod_of_forall` combines these: `τ` is irreducible over `K` with scalar
endomorphisms, `ρ` is irreducible over `K`, and `nonempty_equiv_tprod` gives
`ρ ≅ π₁ ⊠ τ` with `π₁` smooth. It takes absolute irreducibility in the form "every nonzero
subspace of `k ⊗_K V` stable under `k ⊗_K ρ` is everything"; `eq_top_of_isIrreducible`
derives this form from Mathlib's `Representation.IsIrreducible`, and `exists_equiv_tprod` is
the theorem with that hypothesis.
