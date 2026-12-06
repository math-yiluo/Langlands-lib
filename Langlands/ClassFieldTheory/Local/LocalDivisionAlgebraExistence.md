# Central division algebras of every degree over a local field

`Langlands.ClassFieldTheory.Local.exists_centralDivisionAlgebra_finrank_eq_sq` states that over a
nonarchimedean local field `F`, for every positive integer `n`, there is a central division
algebra `D` over `F` with `Module.finrank F D = n ^ 2`. The algebra lives in the universe of `F`
and comes with its `DivisionRing` and `Algebra F D` structures and the facts
`FiniteDimensional F D` and `Algebra.IsCentral F D`.

```lean
theorem exists_centralDivisionAlgebra_finrank_eq_sq
    (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {n : ℕ} (hn : 0 < n) :
    ∃ (D : Type u) (_ : DivisionRing D) (_ : Algebra F D),
      FiniteDimensional F D ∧ Algebra.IsCentral F D ∧ Module.finrank F D = n ^ 2
```

## Proof

The proof uses the local Brauer invariant and does not involve representation theory.

1. Let `x` be the image of `1 ∈ ZMod n` under `denominatorEquiv n hn`. This is the class of
   `1 / n` in the subgroup `denominatorSubgroup n` of `ℚ / ℤ`.
2. `csaOfInvariant F hn x` is a central simple algebra `B` of dimension `n * n`
   (`finrank_csaOfInvariant`) whose local Brauer invariant is `x`
   (`localBrauerInvariant_csaOfInvariant`). Since `finrank F B` is the square of the reduced
   degree (`finrank_eq_reducedDegree_mul_self`), the reduced degree of `B` is `n`.
3. `localBrauerInvariant F` is an additive isomorphism from the Brauer group onto `ℚ / ℤ`. So the
   order of the Brauer class of `B` is the order of `x` in `ℚ / ℤ`. Since `denominatorEquiv` and
   the inclusion of the subgroup preserve orders, this is the additive order of `1` in
   `ZMod n`, which is `n`.
4. The order of the Brauer class of `B` is therefore equal to its reduced degree.
   `divisionRingOfOrderEqReducedDegree` then gives `B` a compatible `DivisionRing` structure: every
   nonzero element is a unit. With this structure, `B` is the required algebra, and
   `n * n = n ^ 2` gives its dimension.

## Remarks

- The private lemma `exists_localDivisionDegree` in
  `Langlands.JacquetLanglands.EllipticCharacterNearOneFromTransfer` has the same statement and
  argument. This module makes the result available to other modules.
- Steps 3 and 4 use the fact that the order of the Brauer class of a central simple algebra
  divides the index of the algebra. So a central simple algebra whose class has order equal to
  its reduced degree is a division algebra. This is the content of
  `divisionRingOfOrderEqReducedDegree` (module `Langlands.Shimura.Unitary.DivisionFromBrauerOrder`).
