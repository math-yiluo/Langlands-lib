# Proof of the Néron–Ogg–Shafarevich criterion

Module `Langlands.AbelianScheme.NeronOggShafarevichProof`. The theorem
`Langlands.AbelianScheme.neronOggShafarevich` proves the Library statement
`Langlands.AbelianScheme.NeronOggShafarevichStatement.{u}` for every universe `u`:

Let `V` be a discrete valuation ring with fraction field `K`, `B` an abelian scheme over
`Spec K` and `ℓ` a prime invertible in `V`. Suppose that for every strictly Henselian
discrete valuation ring `W` with a local homomorphism `V → W` such that the maximal ideal
of `V` generates that of `W`, every fraction field `L` of `W` with a compatible map
`K → L`, and every geometric point of `Spec L`, the finite étale fundamental group of
`Spec L` acts trivially on the rational `ℓ`-adic Tate module of the base change of `B`
to `L`. Then there is an abelian scheme `G` over `Spec V` with an isomorphism from its
generic fibre to `B`.

This is the implication (d) ⇒ (b) of Bosch, Lütkebohmert and Raynaud, *Néron Models*
(1990), §7.4, Theorem 5, printed pp. 183–184, the criterion of Néron, Ogg and
Shafarevich.

## Proof

The theorem is a single term. It applies
`Langlands.AbelianScheme.neronOggShafarevichReduction` (module
`Langlands.AbelianScheme.NeronOggShafarevichReduction`), which proves

```
NeronModelExistenceStatement.{u} →
StrictHenselianRationalTorsionGoodReductionStatement.{u} →
NeronOggShafarevichStatement.{u}
```

and supplies its two premises from proved results in the Library.

1. **Existence of Néron models.** `NeronModelExistenceStatement.{u}` says that every
   abelian variety over the fraction field of a discrete valuation ring has a Néron
   model (*Néron Models*, §1.3, Corollary 2). The proof term is

   ```
   neronModelExistenceReduction
     (weakNeronModelExistenceReduction dvrSmootheningStatement)
     birationalGroupLawSolution neronModelOfWeakNeronModel
   ```

   - `Langlands.AlgebraicGeometry.dvrSmootheningStatement` (module
     `Langlands.AlgebraicGeometry.DvrSmootheningProof`) proves
     `DvrSmootheningStatement`: every scheme of finite type over a discrete valuation
     ring with smooth generic fibre has a smoothening.
   - `Langlands.AbelianScheme.weakNeronModelExistenceReduction` (module
     `Langlands.AbelianScheme.WeakNeronModelExistenceReduction`) proves
     `DvrSmootheningStatement.{u} → WeakNeronModelExistenceStatement.{u}`, so applied to
     the previous theorem it gives a weak Néron model of every abelian variety over `K`.
   - `Langlands.AlgebraicGeometry.birationalGroupLawSolution` (module
     `Langlands.AlgebraicGeometry.BirationalGroupLawSolutionProof`) proves
     `BirationalGroupLawSolutionStatement`: every birational group law on a smooth,
     separated, faithfully flat scheme of finite type over a discrete valuation ring has
     a solution, with domain the whole scheme when the law makes the generic fibre a
     group.
   - `Langlands.AbelianScheme.neronModelOfWeakNeronModel` (module
     `Langlands.AbelianScheme.NeronModelOfWeakNeronModelProof`) proves
     `NeronModelOfWeakNeronModelStatement`: a weak Néron model yields a model with a
     birational group law whose solutions with full domain are Néron models.
   - `Langlands.AbelianScheme.neronModelExistenceReduction` (module
     `Langlands.AbelianScheme.NeronModelExistenceReduction`) proves
     `WeakNeronModelExistenceStatement.{u} → BirationalGroupLawSolutionStatement.{u} →
     NeronModelOfWeakNeronModelStatement.{u} → NeronModelExistenceStatement.{u}`.

2. **Good reduction from rational torsion.**
   `Langlands.AbelianScheme.strictHenselianRationalTorsionGoodReduction` (module
   `Langlands.AbelianScheme.StrictHenselianRationalTorsionGoodReductionProof`) proves
   `StrictHenselianRationalTorsionGoodReductionStatement.{u}`: if `N` is the Néron
   model over `V` of an abelian variety over `K`, `ℓ` is a prime invertible in `V`, `W`
   is a strictly Henselian discrete valuation ring with a local homomorphism `V → W`
   such that the maximal ideal of `V` generates that of `W` and the residue extension is
   separable, `L` is a fraction field of `W` with a compatible map `K → L`, and for
   every `ν` all `ℓ ^ ν`-torsion points of the base change of the abelian variety to
   `L` with values in an algebraic closure of `L` are rational over `L`, then `N` is
   proper with geometrically connected fibres. This is *Néron Models*, §7.4,
   Theorem 5, (c) ⇒ (b).

Inside `neronOggShafarevichReduction` the two premises are combined as follows (see
`NeronOggShafarevichReduction.md`). `CommutativeAlgebra.unramifiedStrictHenselianDvrExtension`
constructs one strictly Henselian discrete valuation ring `W` with a local homomorphism
`V → W` such that the maximal ideal of `V` generates that of `W` and the residue
extension is separable; `L` is its fraction field. The hypothesis of
the criterion at `W`, `L` and the geometric point `Spec (AlgebraicClosure L) → Spec L`,
together with `Tate.PrimeAdic.hasRationalGeometricTorsion_of_rationalMonodromy_eq_one`,
makes every `ℓ ^ ν`-torsion point of `B_L` rational over `L`. The torsion criterion
applied to the Néron model `N` of `B` shows that `N` is proper with geometrically
connected fibres, and `NeronModel.toAbelianScheme` with the inverse of
`NeronModel.toAbelianSchemeGenericIso` gives the abelian scheme over `V` and the
isomorphism of its generic fibre with `B`.

The theorem depends only on the axioms `propext`, `Classical.choice` and `Quot.sound`.
