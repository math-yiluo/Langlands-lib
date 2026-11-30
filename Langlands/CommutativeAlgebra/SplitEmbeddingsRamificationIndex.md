# Ramification index one from embeddings into a discrete valuation ring

The module `Langlands.CommutativeAlgebra.SplitEmbeddingsRamificationIndex` proves a criterion for
ramification index one. Let `A` be a discrete valuation ring with fraction field `K`, and let `H`
be a discrete valuation ring embedded in an algebraically closed field `Ω` over `K`, together
with a local homomorphism `A → H` which lifts the composite `A → K → Ω` through the embedding
`H → Ω` and sends a uniformizer of `A` to a uniformizer of `H`. If all the `K`-embeddings of a
finite separable extension `L / K` into `Ω` carry the integral closure of `A` in `L` into `H`,
then each prime of that integral closure above the maximal ideal of `A` has ramification index
one. Both conditions on `A → H` are needed: for `A = k[[t]] → H = k[[s]]`, `t ↦ s²`, with `k` of
characteristic zero and `L = k((s))`, both embeddings of `L` over `k((t))` carry the integral
closure `k[[s]]` into `H`, yet the prime `(s)` has index two. The theorem says nothing about
residue fields: unramifiedness of the prime in the usual sense also needs a separable residue
field extension, which holds, for instance, when the residue field of `A` is algebraically
closed.

## Setting

- `A` is a discrete valuation ring with fraction field `K`;
- `L / K` is a finite separable field extension, and `B = integralClosure A L`;
- `Ω` is an algebraically closed field with a `K`-algebra structure;
- `H` is a discrete valuation ring with an injective ring map `ι : H → Ω`;
- `φ : A → H` is a local ring homomorphism with `ι (φ a) = a` in `Ω` for every `a : A` (the map
  `A → K → Ω` on the right).

## Declarations

- `integralClosureEmbeddingHom ι hι τ hτ : integralClosure A L →+* H`: for a `K`-embedding
  `τ : L → Ω` with `τ b ∈ ι.range` for all `b ∈ B`, the ring map `B → H` obtained by composing
  `τ` with the inverse of `ι` on its range. `integralClosureEmbeddingHom_spec` states
  `ι (integralClosureEmbeddingHom ι hι τ hτ b) = τ b`. This part needs none of the hypotheses
  on `A`, `H`, `L` or `Ω` beyond the algebra structures.
- `ramificationIdx_eq_one_of_forall_algHom_mem_range`: suppose moreover that the image of the
  maximal ideal of `A` under `φ` is not contained in `(maximalIdeal H) ^ 2` (a uniformizer of `A`
  maps to a uniformizer of `H`), and that **every** `K`-embedding `τ : L → Ω` maps `B` into
  `ι.range`. Then every prime `P` of `B` lying over the maximal ideal of `A` has ramification
  index `P.ramificationIdx A = 1` (Mathlib's `Ideal.ramificationIdx`).

In geometric terms: if all geometric points of the generic fibre of `Spec B → Spec A` extend
over a discrete valuation ring `H` in which a uniformizer of `A` stays a uniformizer, then every
point of `Spec B` over the closed point of `Spec A` has ramification index `1` (and is unramified
when the residue field extension is separable). The criterion applies, for instance, to a finite cover of a curve whose geometric generic points near a closed
point are all defined over the field of Laurent series at that point, with `H` the ring of power
series.

## Proof

Write `τ'` for `integralClosureEmbeddingHom ι hι τ (hsplit τ) : B → H`; since `τ` is a
`K`-algebra map, `τ' ∘ (algebraMap A B) = φ` (checked after applying the injective `ι`).

1. **`P` lies in one of the primes `Q_τ = τ'⁻¹(maximalIdeal H)`.** There are finitely many
   `K`-embeddings `L → Ω`, and at least one (`IsAlgClosed.lift`). If `P` were contained in no
   `Q_τ`, prime avoidance (`Ideal.subset_union_prime`) would give `b ∈ P` with every `τ' b` a unit
   of `H`. The norm `N = Algebra.intNorm A B b ∈ A` satisfies, in `Ω`,
   `N = Algebra.norm K b = ∏_τ τ b` (`Algebra.algebraMap_intNorm`,
   `Algebra.norm_eq_prod_embeddings`), so `φ N = ∏_τ τ' b` is a unit, and `N` is a unit of `A`
   because `φ` is local. But `b` divides `N` in `B` (`Algebra.dvd_algebraMap_intNorm_self`), so
   the unit `N` lies in `P`, contradicting `P ≠ ⊤`.
2. **Ramification index.** `B` is a Dedekind domain (`integralClosure.isDedekindDomain`), finite
   (`IsIntegralClosure.finite`) and torsion-free over `A`, and `maximalIdeal A ≠ ⊥`, so
   `P.ramificationIdx A` equals the classical index `Ideal.ramificationIdx'`
   (`Ideal.ramificationIdx'_eq_ramificationIdx`). If it were not `1`, then
   `(maximalIdeal A) B ≤ P ^ 2` (`Ideal.ramificationIdx'_ne_one_iff`), and mapping along `τ'`
   with `P ≤ Q_τ` from step 1 would give
   `(maximalIdeal A).map φ ≤ (P.map τ') ^ 2 ≤ (maximalIdeal H) ^ 2`, contrary to the hypothesis
   on `φ`.

## Provenance

This is a standard argument of commutative algebra (norms as products of conjugates, and prime
avoidance), formulated here for the use made of it in the Library; no single published statement
is followed.
