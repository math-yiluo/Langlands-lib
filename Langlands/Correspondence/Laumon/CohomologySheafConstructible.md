# Cohomology sheaves of bounded constructible complexes are constructible

Module `Langlands.Correspondence.Laumon.CohomologySheafConstructible`. Let `ℓ` be a prime, `X`
a scheme whose underlying topological space is noetherian, and `K` an object of
`Dᵇc(X)⟦ℚ̄_ℓ⟧`, the bounded constructible derived category of module objects over the condensed
coefficient ring `Profinite.padicAlgClRingObj ℓ` on the small pro-étale site of `X` (`ℚ̄_ℓ` is
the algebraic closure of `ℚ_ℓ`, Mathlib's `AlgebraicClosure ℚ_[ℓ]`). For an integer `i`,
`curveCohomologySheaf ℓ X K i` (module `Langlands.Correspondence.Laumon.EulerPoincare`) is the
cohomology object `Hⁱ(K)` carried to an `ℓ`-adic sheaf by the inverse of weil-conjectures'
equivalence `AlgebraicGeometry.ProEtale.adicSheafEquivCondensedMod ℓ X` between `ℓ`-adic sheaves
and module objects over `ℚ̄_ℓ`.

This is a general fact about the six-functor formalism of weil-conjectures, used for the
lissity statement `InfinityEndLisseStatement` of `Langlands.Correspondence.Laumon.FourierRanks`.
It is not a numbered result of a paper; mathematically it is the standard fact that the
cohomology sheaves of a complex in `D^b_c` are constructible and that constructible sheaves on
the spectrum of a field are lisse.

## Results

- `isAdicConstructibleSheaf_curveCohomologySheaf ℓ X K i`: if `X` has noetherian underlying space,
  `curveCohomologySheaf ℓ X K i` is a constructible `ℓ`-adic sheaf
  (`AlgebraicGeometry.ProEtale.IsAdicConstructibleSheaf`: locally on `X`, lisse on the strata
  of a finite stratification by constructible locally closed subschemes).
- `isAdicLisseSheaf_upperStar_curveCohomologySheaf_of_isField ℓ g K i`: if `X` has noetherian
  underlying space, `F` is a field (in the universe of `X`) and `g : Spec F ⟶ X` is any
  morphism, the pullback `g^* (curveCohomologySheaf ℓ X K i)` (weil-conjectures'
  `adicUpperStar`) is lisse (`AlgebraicGeometry.ProEtale.IsAdicLisseSheaf`: pro-étale locally
  a finite direct sum of copies of `ℚ̄_ℓ`).

## Proofs

**Constructibility.** By definition of `Dᵇc(X)⟦ℚ̄_ℓ⟧` (weil-conjectures'
`AlgebraicGeometry.ProEtale.boundedConstructible`), the second component of the membership
proof `K.property` says that every cohomology object `Hⁱ(K)` is a constructible module object
over `ℚ̄_ℓ` (`IsConstructibleModuleObject`). The module object of the `ℓ`-adic sheaf
`curveCohomologySheaf ℓ X K i = E⁻¹(Hⁱ(K))` is `E(E⁻¹(Hⁱ(K)))`, which is isomorphic to `Hⁱ(K)`
by the counit of the equivalence `E = adicSheafEquivCondensedMod ℓ X`; constructibility of
module objects is invariant under isomorphism
(`AlgebraicGeometry.ProEtale.IsConstructibleModuleObject.of_iso`). On a scheme with
noetherian underlying space, an `ℓ`-adic sheaf whose module object is constructible is a
constructible `ℓ`-adic sheaf
(`AlgebraicGeometry.ProEtale.isAdicConstructibleSheaf_of_isConstructibleModuleObject`, module
`WeilConjectures.SixFunctors.ProEtale.Adic.CondensedModelConstructible`).

**Lissity over a field.** Pullback along any morphism of schemes preserves constructibility
(`AlgebraicGeometry.ProEtale.IsAdicConstructibleSheaf.upperStar`, module
`WeilConjectures.SixFunctors.ProEtale.Adic.Constructible`), so `g^* 𝓗ⁱK` is constructible on
`Spec F`, and a constructible `ℓ`-adic sheaf on the spectrum of a field is lisse
(`AlgebraicGeometry.ProEtale.IsAdicConstructibleSheaf.isAdicLisseSheaf_of_isField`, module
`WeilConjectures.SixFunctors.ProEtale.Adic.AlgClosedField`; that theorem does not assume `F`
algebraically closed). No noetherian hypothesis on `Spec F` is needed beyond the one on `X`
used for constructibility.

## Axioms

`#print axioms` reports `[propext, Classical.choice, Quot.sound]` for both theorems and for each
weil-conjectures theorem they use: `isAdicConstructibleSheaf_of_isConstructibleModuleObject`,
`IsConstructibleModuleObject.of_iso`, `IsAdicConstructibleSheaf.upperStar` and
`IsAdicConstructibleSheaf.isAdicLisseSheaf_of_isField` (all in the namespace
`AlgebraicGeometry.ProEtale`), at weil-conjectures commit
`a25955cde4f85f67bef3149a6efc3efe20c22132`.
