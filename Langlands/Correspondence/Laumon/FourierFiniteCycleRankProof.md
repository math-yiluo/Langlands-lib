# The rank of the vanishing cycles at a finite target point

The module `Langlands.Correspondence.Laumon.FourierFiniteCycleRankProof` proves
`FourierFiniteCycleRankStatement` ([statement](FourierFiniteCycles.md)) as the theorem
`Langlands.Henniart.Laumon.fourierFiniteCycleRank`.

The statement is Laumon, *Transformation de Fourier, constantes d'équations fonctionnelles et
conjecture de Weil*, Publ. Math. IHÉS 65 (1987), the exact sequence of (2.3.2) and Corollaire
(2.3.2.3), pp. 159–160. Let `k` be a finite field, `ℓ ≠ char k` a prime, `ψ ≠ 1` a character
of `k`, and `K` a bounded constructible complex on the affine line `A` whose Weil realization
is perverse, with transform `K' = FTψ(K)`. Let `κ` be a finite field over `k` with
`ringChar κ ≠ ℓ`, `a ∈ κ`, and `z` the closed point of `A'` under `a`. Then:

- the degree `−1` cohomology of the vanishing cycles `RΦ_{η̄}(K')` at the geometric special
  point of the trait at `a` is finite-dimensional, of dimension `r`;
- the degree `−1` cohomology of the stalk of the vanishing cycles of the shifted extended
  kernel `B_K[1]` at `(∞, s̄)` is finite-dimensional, also of dimension `r`;
- `r = stalkRank K' z − genericRank K'`, the signed stalk rank at `z` minus the signed
  generic rank;
- for `a ≠ 0`, `r = −infinitySlopeRank K {1} + slopeOneTwistedSwan K_κ (ψ ∘ Tr) a`, and for
  `a = 0`, `r = −infinitySlopeRank K [0, 1) + infinitySlopeSwan K [0, 1)`.

The slope invariants are signed (see the [statement page](FourierFiniteCycles.md)), so the
last two items are Laumon's `r(V_1) − s(V_1 ⊗ 𝓛ψ(ax))` for `a ≠ 0` and
`r(V_{[0,1[}) − s(V_{[0,1[})` for `a = 0`, where `V` is the local monodromy of `K` at `∞`.

## Proof

The theorem `fourierFiniteCycleRank_of_inputs` ([module](FourierFiniteCycleRankInputs.md))
proves `FourierFiniteCycleRankInputsStatement`: `FourierFiniteVanishingCyclesStatement` and
`FourierLocalRankStatement` together imply `FourierFiniteCycleRankStatement`. The proof applies
it to the Library theorems proving these two statements.

| Statement | Statement page | Theorem | Proof module |
| --- | --- | --- | --- |
| `FourierFiniteVanishingCyclesStatement` | [FourierFiniteCycles](FourierFiniteCycles.md) | `fourierFiniteVanishingCycles` | [FourierFiniteCyclesProof](FourierFiniteCyclesProof.md) |
| `FourierLocalRankStatement` | [FourierRanks](FourierRanks.md) | `fourierLocalRank` | [FourierLocalRankProof](FourierLocalRankProof.md) |

The first is Laumon's Proposition (2.3.2.1): the two vanishing-cycle complexes have cohomology
only in degree `−1`, and the restriction `RΦ_{η̄}(K') ⟶ RΦ(B_K[1])_{(∞, s̄)}` is an
isomorphism. The second is Laumon's Proposition (2.3.1.1): the conductor formula for the stalk
rank at a closed point and the formulas for the generic rank of the transform and the slope
parts of its local monodromy at infinity.

Inside `fourierFiniteCycleRank_of_inputs`, the reduction `fourierFiniteCycleRankReduction`
([module](FourierFiniteCycleRankReduction.md)) uses the special and nearby stalk comparisons
`finiteTargetSpecialStalk` ([module](FourierFiniteSpecialStalk.md)) and
`finiteTargetNearbyStalk` ([module](FourierFiniteNearbyStalk.md)). Euler additivity on the
specialization triangle and concentration in degree `−1` give `r` as the signed rank
difference, the restriction isomorphism carries the dimension to the stalk at `(∞, s̄)`, and the
local rank formulas evaluate the difference for `a ≠ 0` and for `a = 0`.

The proof is the single application

```lean
fourierFiniteCycleRank_of_inputs fourierFiniteVanishingCycles fourierLocalRank
```

All declarations are in the namespace `Langlands.Henniart.Laumon`, and the module imports
`FourierFiniteCycleRankInputs`, `FourierFiniteCyclesProof` and `FourierLocalRankProof`.
`#print axioms fourierFiniteCycleRank` lists only `propext`, `Classical.choice` and
`Quot.sound`.
