# Linearity of compact open Hecke combinations in their coefficients: proof

Lean module: `Langlands.Shimura.PEL.HarrisTaylorCMKottwitzHeckeCombinationLinearProof`.
It proves the statement
`Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.LevelHeckeCombinationLinearStatement`
of the module `Langlands.Shimura.PEL.HarrisTaylorCMKottwitzHeckeCombinationLinear`:

```lean
theorem Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.levelHeckeCombinationLinear :
    LevelHeckeCombinationLinearStatement
```

## What is proved

Let `Kc` be a compact open subgroup of a topological group `G`, `s ⊆ G` a
finite set and `k → k' → R` a tower of commutative rings with
`IsScalarTower k k' R`. The element
`levelHeckeCombination Kc R s c = ∑_{g ∈ s} algebraMap k R (c g) • [Kc g Kc]`
of `LevelHeckeAlgebra R Kc.subgroup` satisfies, for `c₁ c₂ : G → k` and
`a : k`:

1. it is additive in the coefficients: the value at `c₁ + c₂` is the sum
   of the values at `c₁` and at `c₂`;
2. it is homogeneous: the value at `a • c₁` is
   `algebraMap k R a •` the value at `c₁`;
3. replacing `c₁` by `g ↦ algebraMap k k' (c₁ g)`, with `k'` as the
   coefficient ring, gives the same element of the Hecke algebra over `R`.

## Proof

The proof unfolds `levelHeckeCombination` to its finite sum over `s` and
rewrites term by term with `simp only`:

1. `algebraMap k R` is additive, scalar multiplication distributes over
   addition (`add_smul`), and a finite sum of sums splits
   (`Finset.sum_add_distrib`).
2. `algebraMap k R` is multiplicative, `(x * y) • h = x • y • h`
   (`mul_smul`), and scalar multiplication commutes with the finite sum
   (`Finset.smul_sum`).
3. In a scalar tower, `algebraMap k' R (algebraMap k k' x) = algebraMap k R x`
   (`IsScalarTower.algebraMap_apply`), so the two sums agree term by term.

The double-coset elements `doubleCoset Kc g` are not used beyond being
fixed elements of the `R`-module `LevelHeckeAlgebra R Kc.subgroup`.
