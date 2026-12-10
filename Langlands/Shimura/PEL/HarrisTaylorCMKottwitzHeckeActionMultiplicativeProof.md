# Multiplicativity of the action of a compact open Hecke algebra: proof

Lean module: `Langlands.Shimura.PEL.HarrisTaylorCMKottwitzHeckeActionMultiplicativeProof`.
It proves the statement
`Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.LevelHeckeActionMultiplicativeStatement`
of the module `Langlands.Shimura.PEL.HarrisTaylorCMKottwitzHeckeCombinationLinear`:

```lean
theorem Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.levelHeckeActionMultiplicative :
    LevelHeckeActionMultiplicativeStatement
```

## What is proved

Let `Kc` be a compact open subgroup of a topological group `G`, `R` a
commutative ring and `M` a left module over `LevelHeckeAlgebra R Kc.subgroup`
with an `R`-module structure for which
`IsScalarTower R (LevelHeckeAlgebra R Kc.subgroup) M` holds. Write
`T(a) = DistribSMul.toLinearMap R M a` for the `R`-linear operator
`m ↦ a • m`. Then for all `a`, `b` in the Hecke algebra and `m : ℕ`,
`T(a * b) = T(a) ∘ T(b)` and `T(a ^ m) = T(a) ^ m`.

## Proof

The first identity is checked on vectors: both sides send `v` to
`(a * b) • v = a • (b • v)` (`mul_smul`, the associativity of the module
action). It is proved once for arbitrary `x`, `y` as the local fact `hmul`.

The second identity is proved by induction on `m`. For `m = 0` both sides
are the identity, by `one_smul` (the unit law of the module action) and
`pow_zero`. For the step, `a ^ (n + 1) = a ^ n * a` (`pow_succ`), `hmul`
turns the operator of this product into `T(a ^ n) ∘ T(a)`, the induction
hypothesis replaces `T(a ^ n)` by `T(a) ^ n`, and `pow_succ` together with
`Module.End.mul_eq_comp` (multiplication in `Module.End R M` is composition)
gives `T(a) ^ (n + 1)`.

No property of the Hecke algebra other than its ring structure and the
module axioms is used.
