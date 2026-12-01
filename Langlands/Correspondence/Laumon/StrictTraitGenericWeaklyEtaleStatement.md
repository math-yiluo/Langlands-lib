# Weak étaleness of the generic points of the strict target trait

Module `Langlands.Correspondence.Laumon.StrictTraitGenericWeaklyEtaleStatement`, namespace
`Langlands.Henniart.Laumon`. It states one proposition and proves nothing.

## Setting

For a field `k`, the module `Langlands.Correspondence.Laumon.Traits` defines the ring `endRing k`
of an end: the power series in `k[[t]]` that are separable algebraic over `k(t)`. It is a henselian
discrete valuation ring, the henselization of `k[t]` at `t = 0` (`endTraitHenselization`, module
`Langlands.Correspondence.Laumon.EndTraitHenselizationProof`); it is not complete in general. The
same module defines its fraction field `endField k` (the separable closure of `k(t)` in `k((t))`),
the separable generic closure `Ω_s = endGenericClosure k` (the separable closure of `endField k` in
a separable closure of `k((t))`), the maximal unramified subextension
`K^nr = endUnramifiedField k` (generated over `endField k` by the elements of `Ω_s` algebraic over
`k`) and the strict ring `R^nr = endStrictRing k`, the integral closure of `endRing k` in `K^nr`.
The strict target trait is `S^nr = Spec R^nr` (`endStrictTrait k`).

The module `Langlands.Correspondence.Laumon.NearbyCycles` defines the generic point
`strictTraitGenericPoint k : Spec K^nr ⟶ S^nr`, the morphism of spectra of the inclusion
`R^nr ⊆ K^nr`. The geometric generic fibre of a strict chart is formed by base change along this
morphism and then along `Spec Ω_s ⟶ Spec K^nr`, the morphism of spectra of
`algebraMap (endUnramifiedField k) (endGenericClosure k)` (`traitNearbyGeneric`,
`traitNearbyModel`).

A morphism of schemes is *weakly étale* (Mathlib's `AlgebraicGeometry.WeaklyEtale`) when it is flat
and its diagonal is flat. For a morphism of affine schemes `Spec B ⟶ Spec A` this means that the
ring map `A ⟶ B` is weakly étale (weil-conjectures' `AlgebraicGeometry.WeaklyEtale.Spec_iff`): `B`
is flat over `A` and the multiplication map `B ⊗_A B ⟶ B` is flat (Bhatt–Scholze, *The pro-étale
topology for schemes*, Definition 2.3.1).

## The statement

`StrictTraitGenericPointsWeaklyEtaleStatement` (universe `u`): for every field `k : Type u`,

1. `strictTraitGenericPoint k : Spec K^nr ⟶ S^nr` is weakly étale, and
2. `Spec Ω_s ⟶ Spec K^nr`, the morphism
   `Spec.map (CommRingCat.ofHom (algebraMap (endUnramifiedField k) (endGenericClosure k)))`, is
   weakly étale.

## Why it holds

The statement is not taken from a source; it follows from the definitions of the two rings and
standard facts.

1. `K^nr` is algebraic over `endField k`, the fraction field of `endRing k`
   (`isFractionRing_endRing`, module
   `Langlands.Correspondence.Laumon.EndProjectiveStalk`), so `K^nr` is the fraction field of the integral
   closure `R^nr` of `endRing k` in it. A localization `A ⟶ S⁻¹A` is flat and the multiplication
   `S⁻¹A ⊗_A S⁻¹A ⟶ S⁻¹A` is an isomorphism, so it is weakly étale.
2. `Ω_s` is a separable algebraic extension of `endField k`, hence of `K^nr`. It is the filtered
   union of its subextensions that are finite over `K^nr`; each of these is finite separable, hence
   étale over `K^nr`. So `K^nr ⟶ Ω_s` is ind-étale, and ind-étale maps are weakly étale
   (Bhatt–Scholze, Proposition 2.3.3 (1)).

## Use

Weakly étale morphisms are stable under base change and composition, so the statement implies that
the projection `(traitNearbyModel ι f).j` from the geometric generic fibre of every strict chart
to the chart is weakly étale: it is the composite of the base changes of the two morphisms above.
Pullback of module objects along a weakly étale morphism has an exact left adjoint
(weil-conjectures' `weaklyEtaleLowerShriekUpperStarAdjunction`), hence preserves K-injective
complexes.
