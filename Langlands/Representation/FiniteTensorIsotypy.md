# A space isotypic at finitely many commuting factors

`Langlands/Representation/FiniteTensorIsotypy.lean` proves a purely algebraic
structure theorem: a space that is isotypic of irreducible types `ρ i` for each
of finitely many pairwise commuting actions is `(⨂ᵢ V i) ⊗ H`, with `H` the
space of joint intertwiners. It is the algebraic step behind statements of the
form "a vector in an isotypic subspace of a restricted tensor product
decomposes along a finite set of places `S` as a sum of pure tensors
`x_S ⊗ y`", as in the semilocal factorization of Whittaker coefficients of
Kazhdan–Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984), §II.2,
p. 126, where the space of `⨂_{v∈S} V_v`-isotypic vectors is written as
`V_S ⊗ V^S`.

Everything is over an arbitrary field `k`; no topology, smoothness or
finiteness of dimension enters. Irreducibility and Schur's lemma are explicit
hypotheses.

## Setting

- `ι` an index type (finite, `[Fintype ι]`, where needed), monoids `G i`;
- representations `ρ i : Representation k (G i) (V i)`;
- a vector space `F` with representations `π i : Representation k (G i) F`
  that pairwise commute (`hπ : RestrictedTensor.CyclicEvaluation.Commuting π`:
  `π i g` and `π j h` commute for `i ≠ j`);
- a subspace `W ≤ F`.

## Definitions

- `slotRep ρ i : Representation k (G i) (⨂[k] j, V j)`: `G i` acts on the
  factor `i` through `ρ i` and trivially on the others
  (`slotRep_eq`, `slotRep_tprod`, `slotRep_asAlgebraHom`).
- `jointIntertwiners ρ π W`: the subspace of linear maps
  `T : (⨂ⱼ V j) →ₗ[k] F` with values in `W` such that
  `T (slotRep ρ i g x) = π i g (T x)` for all `i`, `g`, `x`.
- `jointEval ρ π W : (⨂ⱼ V j) ⊗[k] jointIntertwiners ρ π W →ₗ[k] F`, the
  evaluation `y ⊗ T ↦ T y` (`jointEval_tmul`); its values lie in `W`
  (`jointEval_mem`).
- `factorIntertwiners ρ π W i`: the set of `G i`-equivariant linear maps
  `V i → F` (for `ρ i` and `π i`) with values in `W`.
- `IsPureAt ρ π i w`: there is `x : V i` whose annihilator in the monoid
  algebra `k[G i]` (acting through `ρ i`) kills `w` (acting through `π i`).
  When `ρ i` is irreducible this says that `x ↦ w` extends to a
  `G i`-equivariant map from `V i`.

## Main theorems

Assume every `ρ i` is irreducible (`[∀ i, (ρ i).IsIrreducible]`) and has
scalar self-intertwiners (`hS : ∀ i φ, ∃ c, φ = c • id`).

- `jointEval_injective [Fintype ι] hπ hS`: `jointEval ρ π W` is injective.
- `range_jointEval [Fintype ι] hπ hS hiso`: if for every `i`
  (`hiso i : W ≤ ⨆ T ∈ factorIntertwiners ρ π W i, range T`) the space `W` is
  spanned by the images of the `G i`-equivariant maps `V i → W`, then
  `range (jointEval ρ π W) = W`.

Together: `(⨂ᵢ V i) ⊗ jointIntertwiners ρ π W ≃ W` by evaluation. The
isotypy hypothesis is imposed one factor at a time; the theorem upgrades it to
joint isotypy for the tensor product.

Supporting results: `apply_asAlgebraHom` (an intertwiner intertwines the
monoid algebra actions), `jointIntertwiners_map_asAlgebraHom` (a joint
intertwiner carries `⨂ᵢ ρ̂ i (a i)` to the product of the commuting operators
`π̂ i (a i)`), `apply_mem_of_le_iSup`, `asAlgebraHom_mem_of_le_iSup`,
`algebraProduct_mem` (`W` is stable under the actions), `mem_span_isPureAt`,
`IsPureAt.asAlgebraHom`, `mem_span_isPureAt_finset`,
`mem_range_jointEval_of_isPureAt`.

## Proof

The density theorem enters through
`CommutingFamily.exists_asAlgebraHom_eq_on` (from
`Langlands.Representation.CommutingFamilyUniqueness`): for irreducible `ρ i`
with scalar self-intertwiners, every linear map `V i → V i` agrees on a given
finite set with `ρ̂ i (a)` for some `a ∈ k[G i]`. Products of the commuting
operators `π̂ i (a i)` over a finite set are
`CyclicEvaluation.algebraProduct`.

**Injectivity.** Choose bases `b i` of the `V i` and the product basis
`Basis.piTensorProduct b` of `⨂ᵢ V i`; write `z = Σ_p B p ⊗ c p`. Fix an index
`p₀` and a pure tensor `⨂ y`. By density choose `r i ∈ k[G i]` acting on the
finitely many basis vectors occurring in `z` as the rank-one map
`v ↦ (b i).coord (p₀ i) v • y i`. Then `⨂ᵢ ρ̂ i (r i)` sends `B p` to
`δ_{p p₀} ⨂ y`, so applying `algebraProduct π hπ univ r` to
`jointEval z = 0` and using `jointIntertwiners_map_asAlgebraHom` gives
`c p₀ (⨂ y) = 0`. Hence every `c p₀` vanishes on pure tensors, so `c = 0`.

**Surjectivity.** `W` is stable under every `π̂ i (a)` because it is spanned
by images of equivariant maps.

1. *One factor* (`mem_span_isPureAt`). Write `w = Σ_T T (x T)` with `T` in
   `factorIntertwiners`, choose a basis `e` of `V i` and, by density, `a q`
   acting on the vectors `x T` as `v ↦ e.coord q v • e q`. Then
   `π̂ i (a q) w = (Σ_T e.repr (x T) q • T) (e q)` is pure at `i` (witness
   `e q`), and `w = Σ_q π̂ i (a q) w`.
2. *Other factors* (`IsPureAt.asAlgebraHom`). Purity at `j` is preserved by
   `π̂ i (a)` for `i ≠ j`, since the actions commute.
3. *All factors* (`mem_span_isPureAt_finset`). Induction over a finite set of
   indices `J`: `W` is spanned by its vectors that are pure at every index of
   `J` (apply step 1 at the new index to each such vector, and step 2 to keep
   purity at the old ones).
4. *Assembly* (`mem_range_jointEval_of_isPureAt`). Let `w ∈ W` be pure at every
   `i`, with witnesses `x i ≠ 0` (if `w = 0` there is nothing to show). By
   irreducibility choose sections `sec i y` with `ρ̂ i (sec i y) (x i) = y`.
   The vector `Π_i π̂ i (a i) w` depends only on the vectors
   `ρ̂ i (a i) (x i)` (purity, one factor at a time), so
   `y ↦ Π_i π̂ i (sec i (y i)) w` is multilinear; its lift `T` to `⨂ᵢ V i` is a
   joint intertwiner with values in `W`, and `T (⨂ x) = w`, i.e.
   `w = jointEval (⨂ x ⊗ T)`.
