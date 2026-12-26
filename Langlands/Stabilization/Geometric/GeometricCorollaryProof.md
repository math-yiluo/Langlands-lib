# Proof of the geometric corollary and its restriction to each part

The theorem `geometricCorollary` proves `GeometricCorollaryStatement` of the
module `GeometricCorollary`. The implication from Global Theorem 1 to
Global Theorem 1′ is Corollary 10.4 on p. 141 of J. Arthur’s manuscript
*A stable trace formula I. General expansions* (2002). Page numbers here
refer to that manuscript. The theorem also gives the consequences for the orbital
forms in Lemma 7.2 (pp. 95–96), the two expansions (10.10) and (10.11) of
Proposition 10.3 with one threshold on each semisimple part, and the
comparison on each part. `EndoscopicLevelFormsStatement` is the premise of the
statement. The proof passes it to `leviCoefficientFormula`.

The table lists the Library theorems used in the proof.

| Theorem | Statement |
| --- | --- |
| `localization` | `LocalizationStatement` |
| `orbitalSupport` | `OrbitalSupportStatement` |
| `invariantGeneration` | `InvariantGenerationStatement` |
| `orbitalGeneration` | `OrbitalGenerationStatement` |
| `leviCoefficientFormula` | `LeviCoefficientFormulaStatement` |
| `orbitalComparisonOfElliptic` | `OrbitalComparisonOfEllipticStatement` |
| `coefficientInduction` | `CoefficientInductionStatement` |

## Finitely many indices over one part (`finite_part`)

Let `B p` be a basis of the space `A.D.U p` of distributions on the part `p`,
indexed by `J p`. Let `E` be a set of indices with `A.T.DiscreteIndices E`.
Then for every part `p` the set of `j` with `⟨p, j⟩ ∈ E` is finite.

If `J p` is empty there is nothing to prove. Otherwise pick `j`. Some test
`f` has support meeting the locus of `p`. If no test did, the first assertion
of `localization` would make every element of `A.D.U p` vanish on every test,
and the basis vector `B p j` would be zero. The support of the single test `f`
is bounded. By discreteness, only finitely many indices of `E` lie over parts
whose locus meets this support, and every `⟨p, j⟩ ∈ E` is one of them.

The lemma is used for the invariant bases `A.D.A` with `L.ΓE` and for the
extended endoscopic bases `A.D.B` with `L.ΔE`.

## Invariant generation at every setting (`OrdinaryData.generated`)

For ordinary data `O`, the second part of `invariantGeneration` applies to
the expansion (2.8) `O.expansion`. Its other inputs are the restriction laws
`O.restriction`, the elliptic inputs `O.elliptic`, and the finiteness of
`{j | ⟨p, j⟩ ∈ L.Γ}` for each part `p`. This finiteness follows from
`finite_part` for `L.ΓE`, because `L.Γ ⊆ L.ΓE` by `orbitalSupport`. The
conclusion used is `L.InvariantGenerated`.

## One threshold on each part (`OrdinaryData.uniform`)

`L.EndoscopicFormula` gives the expansion (10.10) at each index of `L.ΓE`.
For quasi-split `G` it gives the expansion (10.11) at each index of `L.ΔE`.
Each holds for all sufficiently large `S`, with a threshold depending on the
index. On a fixed part `p` the relevant indices are finitely many by
`finite_part`. Finitely many eventual conditions along `atTop` hold together
eventually (`Filter.eventually_all_finite`). If `G` is quasi-split, the two
families of conditions are combined. Otherwise the stable clause is vacuous.
This gives `OrdinaryData.FormulasOnParts`.

## Global Theorem 1′ for one setting (`OrdinaryData.compare`)

`orbitalComparisonOfElliptic` gives `L.OrbitalComparison` from the
restriction laws, the expansion (2.8) and the expansions of Proposition 10.3.
It also needs eventual conditions for large `S`. Intersecting `O.elliptic`
with `H.global` gives, at each large `S`, the elliptic support inputs and
Global Theorem 1 for `G` and its proper Levi subgroups, and the stability of
the first factor of a stable product. `H.largeΓ` and `H.largeΔ` give the
admissibility of the products that occur.

## The comparison on one part (`compare_part`)

Assume the restriction laws, `A.C.Covers .orbital L.ΓE L.ΔE` and
`L.OrbitalComparison`. Then `PartComparison A p` holds for every part `p`.

* Equality. Both sides are images under `(A.D.A p).repr.symm`, so it suffices
  to compare coordinates. At an index `⟨p, j⟩ ∈ L.ΓE` the coordinates agree by
  the first part of `L.OrbitalComparison`. Elsewhere both vanish by the first
  two clauses of `Covers`.
* Vanishing off the stable basis. Let `G` be quasi-split and suppose the
  residual coordinate at `⟨p, d⟩` is nonzero, with `⟨p, d⟩ ∉ A.D.Δ`. By
  `Covers`, `⟨p, d⟩ ∈ L.ΔE`. By `orbitalSupport` and the restriction laws,
  `L.Δ = L.ΔE ∩ A.D.Δ`, so `⟨p, d⟩ ∉ L.Δ`. The second part of
  `L.OrbitalComparison` then makes `b^G(⟨p, d⟩)` vanish. This is the
  residual coordinate, a contradiction.
* Stability. The residual block, the invariant block minus the proper sum on
  `p`, is the finite linear combination of the vectors of `A.D.B p` with its
  residual coordinates as coefficients. By the previous point, every vector
  with a nonzero coefficient has its index in `A.D.Δ`. By the definition of
  `A.D.Δ`, such a vector vanishes on every stably null test. Hence so does the
  residual block.

## The theorem

Fix the coefficient system `C`, the solution `b`, the families `L` and `O`,
the hypotheses `C.Inputs`, `C.IsSolution b` and `InductionTransfer`, a setting
`i`, sets `Vram` and `Vfund` with `Vram ∪ Vfund ⊆ i.val.V`, and comparison
inputs `H`.

1. `orbitalGeneration` takes the solution property, invariant generation at
   every setting (`OrdinaryData.generated`), the restriction laws and
   `InductionTransfer`. At `i` it gives `ProperGenerated`, `ResidualGenerated`
   and `Covers .orbital L.ΓE L.ΔE`.
2. `leviCoefficientFormula` takes the premise `EndoscopicLevelFormsStatement`,
   `H.variation`, the discreteness of `L.ΓE` (`O.discrete`) and of `L.ΔE`
   (`H.discrete`), `Covers` and `H.level`. It gives `L.EndoscopicFormula`.
3. `OrdinaryData.compare` gives `L.OrbitalComparison`.
4. `coefficientInduction` with `C.Inputs` and `C.IsSolution b` gives
   `C.Supported i (b i)`. Its orbital component contains `FormSupport .orbital`.
5. The last assertion of `orbitalSupport` takes `InvariantGenerated`,
   `ProperGenerated`, `FormSupport .orbital`, the restriction laws and
   `L.OrbitalComparison`. It gives `FormsAgree .orbital` and
   `ResidualStable .orbital h` for every proof `h` that `G` is quasi-split.
6. The five conclusions are `OrdinaryData.uniform` (from step 2), step 3,
   the two parts of step 5, and `compare_part` (from steps 1 and 3).
