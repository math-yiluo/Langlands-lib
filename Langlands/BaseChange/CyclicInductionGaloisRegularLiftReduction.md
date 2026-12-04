# Theorem 5.6 of Henniart–Herb from the parabolic lift and the irreducibility step

The module `Langlands.BaseChange.CyclicInductionGaloisRegularLiftReduction`
defines the proposition

```text
CyclicInductionGaloisRegularLiftReductionStatement :=
  CyclicInductionParabolicLiftStatement →
  CyclicInductionGaloisRegularIrreducibilityStatement →
  CyclicInductionGaloisRegularLiftStatement,
```

all at the universe levels `u, v, uV, uW` (base field, extension, spaces of
the representations of `GL(F)` and of `GL(E)`), and proves it as
`cyclicInductionGaloisRegularLift_of_parabolicLift`. The two premises are
open inputs of the reduction; the module proves neither.

## The proof

This is the proof of Henniart–Herb, Theorem 5.6 (printed p. 153). Given the
data of `CyclicInductionGaloisRegularLiftStatement`, the irreducibility step,
applied to the same blocks `τ_a`, lifts `π_a`, operators, constants and
elements `e_a` and to the Galois regularity of the `τ_a`, gives that
`π = π₁ × ⋯ × π_r` is irreducible and generic. The parabolic lift then
applies: the `τ_a` and `π_a` are irreducible, `τ = τ₁ × ⋯ × τ_r` is
irreducible by hypothesis and `π` by the first step, and it gives the
`κ`-lift with the operator `inducedKappaIntertwiner` and the constant
`κ(h ε)⁻¹ c₁ ⋯ c_r`. The three conjuncts of the conclusion are these.

## Source

G. Henniart and R. Herb, *Automorphic induction for GL(n) (over local
non-archimedean fields)*, Duke Math. J. 78 (1995), 131–192, Theorem 5.6 and
its proof, printed p. 153. `henniart-herb-1995-induction`, SHA-256
`5e753525048b08007d9605baa9019c8e792512887305ec2e39ae9c3bee6a963e`.
