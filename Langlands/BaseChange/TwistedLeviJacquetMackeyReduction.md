# The Mackey relations on Levi products: reduction to associated induction

## Setting

Let `F` be a characteristic-zero nonarchimedean local field, `E` a field extension of `F` with
an `F`-algebra automorphism `σ` such that `IsCyclicAlgebra σ l` (a cyclic extension of degree
`l` with generator `σ`), acting entrywise on matrices, and `B` a block shape of `n`, with Levi
product `M_B = ∏ᵢ GL_{Bᵢ}(E)`. The descent operators use the unnormalized relative induction
and Jacquet functors along `relParabolic E B C` for the proper refinements `C` of `B`, and
arbitrary Haar measures on the Levi products.

## The statement

`TwistedLeviJacquetMackeyReductionStatement.{u', v', z'}` is the implication

```
TwistedLeviAssociatedInductionStatement.{u', v', z'} →
  TwistedLeviAssociatedInductionStatement.{u', v', max v' z'} →
    TwistedLeviJacquetMackeyStatement.{u', v', z'}
```

- `TwistedLeviAssociatedInductionStatement` (module
  `Langlands.BaseChange.TwistedLeviAssociatedInductionStatement`) compares two refinements `Q`
  and `S` of `B` whose flattened Levi factors are conjugate by a permutation `w` in the Weyl
  group of `M_B`. For an admissible finite-length σ-pair `(ρ, a)` of the first Levi factor, it
  asserts that the normalized inductions to `M_B` of `ρ` and of its transport by `w` have the
  same twisted distribution, the two inducing operators having the same underlying linear map
  `a`. This is the identity `i_{G N(w)} ∘ w = i_{G M(w)}` of Bernstein–Deligne–Kazhdan (1986),
  §5.4, Lemma (iii), as used with the twisting operator in the proof of Rogawski (1988),
  Lemma 8.2. Its third universe is that of the carrier of `ρ`.
- `TwistedLeviJacquetMackeyStatement` (module
  `Langlands.BaseChange.TwistedLeviJacquetMackeyStatement`) asserts, for induction transfers
  `CT C` and Jacquet transfers `L C` over the proper refinements `C` of `B`, that the operators
  `T C : x ↦ x ∘ (L C ∘ CT C)` preserve the proper induced span, act on each induced piece by a
  scalar modulo the pieces with strictly more blocks, with nonzero diagonal scalar, and that
  the products `T C * T D` lie in the linear span of the operators. This is Rogawski (1988),
  Lemma 8.2 and §9. Its third universe `z'` is that of the carriers of the inducing
  representations.

The hypothesis is needed at two carrier universes. The relations of each `T C` with the induced
pieces apply the geometric lemma to an induction whose coefficient lies in `Type z'`. The
composition `T C * T D` applies it to the relative Jacquet module of a relative induced
representation, and the unnormalized relative induction of a representation on a space in
`Type z'` is realized on functions on the Levi product, a space in `Type (max v' z')`. When
`v' ≤ z'` the two instances of the hypothesis coincide.

The implication is derived from the sources: it is the proof of Rogawski (1988), Lemma 8.2,
from the geometric lemma (his Lemma 8.1, after Bernstein–Zelevinsky (1977), Geometrical
Lemma 2.12 and Theorem 5.2) and the
associated-Levi identity, together with the count of §9, following Bernstein–Deligne–Kazhdan
(1986), §5.4 Corollary and §5.5. Neither source states it as a separate result.

## The proof

`twistedLeviJacquetMackeyReduction` is `twistedLeviJacquetMackey_of_associatedInduction` of the
module `Langlands.BaseChange.TwistedLeviMackeyRelations`. The modules it rests on are grouped
as follows.

**The twisting operator on the geometric lemma.** The orbit representatives of the geometric
lemma for block parabolics of `GL_n` are permutation matrices, which the entrywise action
fixes. `Langlands.Representation.Geometric.SupportAutomorphism`,
`Langlands.Representation.Geometric.ParabolicSupportOrbitEvaluation`,
`Langlands.Representation.Induction.CompactIntegralTransport`,
`Langlands.Representation.Induction.SplitStagesCoefficientTransport` and the modules
`ParabolicOrbitAutomorphism`, `ParabolicOrbitCompactAutomorphism`,
`ParabolicOrbitNormalizedAutomorphism`, `ParabolicInductionSupportAutomorphism` and
`ParabolicSupportJacquetAutomorphism` of `Langlands.BaseChange` show that the support
filtration of the Jacquet module of an induced representation is stable under the twisting
operator and identify the operator on each graded piece. The modules
`ProductLeviRestrictionAutomorphism`, `ProductLeviInductionAutomorphism`,
`ProductLeviJacquetSupportStability`, `ProductLeviSupportJacquetAutomorphism` and
`ProductLeviJacquetSupportGradedAutomorphism` carry this to the geometric lemma inside a Levi
product. `Langlands.BaseChange.TwistedCharacter.StableFiltration` adds twisted traces over a
finite stable filtration, and `ProductLeviGeometricTwistedTrace` obtains the twisted trace of
the normalized Jacquet module of a normalized induction as a sum over the block-minimal
double-coset representatives.

**Relative and unnormalized form.** `RelativeInductionAutomorphism`,
`RelativeGeometricTwistedTrace`, `RelativeGeometricPieceOperator`, `RelativeGeometricPieceTrace`
and `RelativeGeometricInductionTrace` rewrite the expansion for the unnormalized relative
functors on `M_B`, with explicit operators on the coefficients of the terms.
`RelativeInductionStageTrace` treats induction in stages and the half moduli,
`RelativeGeometricSourceCoefficient` and `RelativeGeometricSourceJacquet` identify the
coefficient of each term with a relative Jacquet module of the original inducing
representation, and `RelativeGeometricAssociatedTrace` uses the association hypothesis to
replace the induction from the target intersection of a cell by the induction from its source
intersection. `RelativeGeometricTransferSum` sums over the cells and returns to the ambient
Levi product `M_B`. In `exists_relativeGeometricJacquetTraceSum`, a relative induction to `M_B`
from a source refinement is restricted to a target refinement by the relative Jacquet module,
whose twisted distribution is a distribution on the target Levi product. The theorem states
that this distribution, precomposed with an induction transfer `CT` from the tests on `M_B` to
the tests on the target Levi product, equals a sum of twisted distributions on `M_B`: those of
the relative inductions to `M_B` of the relative Jacquet modules of the inducing
representation along a finite family of refinements of the source. The precomposition with
`CT` is part of the identity; without it the two sides are distributions on different groups.

**Carrier universes.** The transfers `CT C` and `L C` are assumed for carriers in `Type z'`.
`Langlands.Representation.Smooth.AdmissibleSmallRealization` realizes an admissible
representation of a first-countable nonarchimedean group on a space in any prescribed
universe, `TwistedLeviJacquetTensor`
supplies the functoriality of the relative Jacquet module in the representation, and
`TwistedLeviTransferUniverse` shows that the two transfer properties then hold for carriers in
every universe, in particular for the induced function models.

**Descent operators.** `TwistedLeviJacquetExactness` and `TwistedLeviJacquetTransitivity` give
admissibility, finite length, exactness and transitivity of the relative Jacquet modules.
`TwistedLeviMackeyTraceTransfer`, `TwistedLeviMackeyInducedTrace` and
`TwistedLeviMackeyEndomorphism` compute `x ∘ (L C ∘ CT C)` on a generator as the twisted trace
of the induction of its relative Jacquet module and construct the endomorphisms `T C`.
`TwistedLeviMackeyRefinements` and `TwistedLeviMackeyExpansion` package the geometric expansion
as `HasLeviDescentGeometricExpansion`, and `TwistedLeviMackeyGeometricTrace` proves it from the
association hypothesis (`exists_leviDescent_geometricTraceSum`).

**The relations.** In `TwistedLeviMackeyDiagonal` the scalar of `T C` on the piece of `D` is the
number of cells whose source refinement is all of `D`; the other cells have strictly more
blocks, and for `C = D` the identity cell makes the count positive. In
`TwistedLeviMackeyComposition` the expansion at carrier universe `max v' z'` and transitivity
of relative Jacquet modules give `T C * T D = ∑ᵢ T (D.further (R i))` over the source
refinements `R i` of the expansion. `TwistedLeviMackeyRelations` assembles the four parts of
`HasLeviJacquetMackeyRelations` and passes from the given extension `E` to its presentation as
a `p`-adic field, in which `TwistedLeviAssociatedInductionStatement` is formulated.

This module proves the implication only. It does not prove
`TwistedLeviAssociatedInductionStatement`.

## Sources

- J. D. Rogawski, *Trace Paley–Wiener theorem in the twisted case*, Trans. Amer. Math. Soc.
  309 (1988), 215–229. Literature ID `rogawski-1988-twisted-trace-paley-wiener`, SHA-256
  `86fbe930fc1db80a3a0f279db5d83af85b7e37dc7e041d813ebc9f5fdcb7c274`. Lemmas 8.1 and 8.2
  are stated on printed p. 222 (PDF p. 8); the proof of Lemma 8.2 and §9 with
  Proposition 9.1 are on printed p. 223 (PDF p. 9). The normalized induction and Jacquet
  functors with their twisting operators are in §3, printed p. 218 (PDF p. 4).
- J. Bernstein, P. Deligne and D. Kazhdan, *Trace Paley–Wiener theorem for reductive p-adic
  groups*, J. Analyse Math. 47 (1986), 180–192. Literature ID
  `bernstein-deligne-kazhdan-1986-trace-paley-wiener`, SHA-256
  `2f422d01982c19c65541cb15297694b573ec517220fe7ecd3c0ec180c8c1e472`. §5.4, Lemma and
  Corollary, and §5.5 (printed pp. 189–190).
- I. N. Bernstein and A. V. Zelevinsky, *Induced representations of reductive p-adic groups.
  I*, Ann. Sci. École Norm. Sup. (4) 10 (1977), 441–472. Literature ID
  `bernstein-zelevinsky-1977-induced-i`, SHA-256
  `8424600228ab72c5937e45edceefcae410a2a0b8f5ebf282185691542aa89092`. §§2.11–2.12 with the
  Geometrical Lemma (printed p. 448, PDF p. 9), which the source derives in §6.4 from the
  orbit filtration of Theorem 5.2 (printed p. 460, PDF p. 21).
