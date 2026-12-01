# The monodromy of a lisse sheaf has its rank

The module `Langlands.Correspondence.Laumon.LisseMonodromyRankProof` proves
`Langlands.Henniart.Laumon.LisseMonodromyRankStatement` of the module
`Langlands.Correspondence.Laumon.FourierZeroExtensionInputs`, as the theorem
`Langlands.Henniart.Laumon.lisseMonodromyRank`.

Let `F` be a lisse `ℓ`-adic sheaf on an integral scheme `Y`, `K` a field with separable closure
`Ω`, and `g : Spec K → Y` a morphism. The statement says that the monodromy representation of
`Gal(Ω/K)` on the stalk of `g^*F` (`fieldMonodromyRepresentation`) has dimension the rank of `F`
(`lisseRank`), the dimension of the stalk of `F` at the generic geometric point
`Spec K(Y)^alg → Y` (`genericGeometricPoint`). The derivation of Laumon's Corollaire (2.3.1.3)
(G. Laumon, *Transformation de Fourier, constantes d'équations fonctionnelles et conjecture de
Weil*, Publ. Math. IHÉS 65 (1987), p. 159) uses it for the local monodromy at `∞`, as in the
remark of (2.2.1), p. 155, that the local monodromy `F_{η̄_x}` at a point `x` of a curve has
rank `r(F)`.

## Contents

| Declaration | Content |
| --- | --- |
| `lisseMonodromyRank` | `LisseMonodromyRankStatement` |

## Proof

The representation `fieldMonodromyRepresentation ℓ K Ω (g^*F)` acts on the stalk of `g^*F` at
the geometric point `s : Spec Ω̄ → Spec K` (`fieldGeometricPoint`, with `Ω̄` the algebraic
closure of `Ω`). This stalk is `Γ(Spec Ω̄, s^*(g^*F))`, which is by definition the stalk
`geometricStalkFunctor ℓ s (g^*F)` of weil-conjectures. Two results of weil-conjectures finish
the proof:

- `AlgebraicGeometry.ProEtale.finrank_geometricStalkFunctor_upperStar`: the stalk of `g^*F` at
  `s` has the dimension of the stalk of `F` at `g ∘ s`;
- `AlgebraicGeometry.ProEtale.IsAdicLisseSheaf.finrank_geometricStalkFunctor_eq`: on an
  irreducible scheme the stalks of a lisse sheaf at any two geometric points have the same
  dimension. Here it compares the stalks at `g ∘ s` and at the generic geometric point; the
  second has dimension `lisseRank ℓ Y F` by definition.
