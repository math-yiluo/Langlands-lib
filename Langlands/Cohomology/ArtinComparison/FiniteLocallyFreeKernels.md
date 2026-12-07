# Kernels and cokernels of finite locally free sheaves of modules on a space

This module collects general facts about sheaves of modules `SheafOfModules S` over a
sheaf of rings `S` on a topological space `X` (`X : TopCat.{0}`, `S : Sheaf
(Opens.grothendieckTopology X) RingCat.{0}`). The notion of finite local freeness is
`IsFiniteLocallyFreeModule M` from `Langlands.Cohomology.ArtinComparison.FiniteLocallyFreeModules`:
every point `x` has an open neighbourhood `U` and a natural number `d` with an
isomorphism `free (Fin d) ≅ M.over U`, where `M.over U` is the restriction of `M` to the
site of opens contained in `U`.

The two main results are:

- `IsFiniteLocallyFreeModule.kernel_biprod p hN hM`: if `p : N ⟶ M` is an epimorphism
  and `N`, `M` are finite locally free, then the biproduct `kernel p ⊞ M` is finite
  locally free. (Locally `N` splits as `kernel p ⊞ M`, so `kernel p ⊞ M` is locally
  isomorphic to `N`; the kernel itself is not shown to be locally free.)
- `IsFiniteLocallyFreeModule.isFinitePresentation_cokernel φ hE' hE`: the cokernel of
  any morphism `φ : E' ⟶ E` between finite locally free modules satisfies
  `SheafOfModules.IsFinitePresentation`.

These are standard facts of sheaf theory (an epimorphism of sheaves is locally
surjective; a locally split epimorphism of locally free modules has a locally free
complement; a cokernel of a map of finite free modules is finitely presented). The
module is the formal input to the reduction in
`Langlands.Cohomology.ArtinComparison.ProperLocallyFreeAlgebraizationReduction`, where
they play the role of the corresponding steps of Serre's proof of GAGA Théorème 3
(Serre, *Géométrie algébrique et géométrie analytique*, n. 17).

## Restricting trivializations

- `restrictFreeIso h b`: for opens `W ≤ V` and a trivialization `b : free (Fin d) ≅
  M.over V`, the trivialization `free (Fin d) ≅ M.over W`. It is the composite of the
  isomorphism `free (Fin d) ≅ (overMap S (homOfLE h)).obj (free (Fin d))` given by
  `mapFreeIso` and `overMapUnitIso` (restriction preserves the unit module and free
  modules), the image of `b` under the restriction functor `overMap S (homOfLE h)`, and
  the component at `M` of the isomorphism `overFunctorMap S (homOfLE h)` identifying
  restriction to `V` followed by restriction to `W` with restriction to `W`.
- `restrictFreeIso_freeHomEquiv_val`: the `j`-th basis section of `restrictFreeIso h b`,
  evaluated at an open `W'` over `W`, is the `j`-th basis section of `b` evaluated at
  the same open viewed over `V`. Proof: `ιFree j ≫ (restrictFreeIso h b).hom` unfolds
  (`ιFree_mapFreeIso_hom_assoc`) to the image of `ιFree j ≫ b.hom` under restriction,
  and the claimed equality then holds by definition.

## Epimorphisms are locally surjective

- `exists_local_preimage p t hx`: let `p : N ⟶ M` be an epimorphism, `t` a section of
  `M` over `V` and `x ∈ V`. Then there are an open `W ≤ V` containing `x` and a section
  `u` of `N` over `W` with `p u = t|_W`. Proof: the functor `SheafOfModules.toSheaf S`
  to sheaves of abelian groups preserves the pushout of `p` along itself
  (`toSheaf_preservesColimit` from
  `Langlands.AlgebraicGeometry.Modules.ClosedImmersionHigherDirectImageVanishingProof`),
  hence preserves the epimorphism `p` (`preserves_epi_of_preservesColimit`). An
  epimorphism of sheaves of abelian groups on a space is locally surjective
  (`TopCat.Sheaf.isLocallySurjective_iff_epi`), and `TopCat.Presheaf.isLocallySurjective_iff`
  gives the neighbourhood `W` and the preimage `u`.
- `exists_local_preimages p t hx`: the same for a finite family `t : Fin m → M(V)`,
  with one neighbourhood for all members. Proof: take the neighbourhoods `W j` of the
  single sections and intersect `V ⊓ ⨅ j, W j`; restrict the preimages to it and use
  naturality of `p`.
- `overSectionOfElement u`: a section `u` of `N` over `W` as a global section of the
  restriction `N.over W` (its value at `W' → W` is the restriction of `u` to `W'`).
- `exists_local_section p b hx`: let `p : N ⟶ M` be an epimorphism, `b : free (Fin m)
  ≅ M.over V` and `x ∈ V`. Then there are an open `W ≤ V` containing `x` and a morphism
  `s : M.over W ⟶ N.over W` with `s ≫ p.over W = 𝟙`. Proof: lift the `m` basis sections
  of `b` (evaluated on `V`) to sections `u j` of `N` on a common neighbourhood `W`
  (`exists_local_preimages`); the morphism `σ : free (Fin m) ⟶ N.over W` with basis
  sections `overSectionOfElement (u j)` satisfies `σ ≫ p.over W = (restrictFreeIso h
  b).hom`, checked on the basis sections (`freeHomEquiv` is injective) and on each open
  `W'` over `W` using `restrictFreeIso_freeHomEquiv_val`, naturality of `p` and the
  compatibility of the basis sections of `b` under restriction. Then `s :=
  (restrictFreeIso h b).inv ≫ σ`.

## Splitting and restriction of kernels and biproducts

- `isoKernelBiprodOfSection q s hs`: in an abelian category, if `s ≫ q = 𝟙 B` for `q :
  A ⟶ B`, then `A ≅ kernel q ⊞ B`, with forward map `(kernel.lift q (𝟙 - q ≫ s), q)` and
  inverse `biprod.desc (kernel.ι q) s`.
- `overFunctor_preservesLimit F W`: restriction `overFunctor S W` preserves every limit
  of a diagram indexed by a small category in `Type`. Proof: limits of sheaves of
  modules are created by `SheafOfModules.forget` and computed objectwise
  (`PresheafOfModules.evaluationJointlyReflectsLimits`), and the value of the restriction
  at `W' → W` is the value of the module at `W'`
  (`SheafOfModules.evaluation S (op W'.left)` preserves the limit).
- Instances `overFunctor_preservesFiniteLimits`, `overFunctor_additive` (addition of
  morphisms is computed sectionwise, so `map_add` holds by definition),
  `overFunctor_preservesBinaryBiproducts` (from preservation of binary products), and
  `overFunctor_preservesColimits` (restriction is a left adjoint, by the Mathlib
  instance for `pushforward`).
- `overKernelBiprodIso p W : (kernel p ⊞ M).over W ≅ kernel (p.over W) ⊞ M.over W`,
  from `Functor.mapBiprod` and `PreservesKernel.iso`.

## Main results

- `IsFiniteLocallyFreeModule.kernel_biprod`. Proof: at a point `x`, take trivializations
  `bN` of `N` on `U` (rank `n`) and `bM` of `M` on `V`. By `exists_local_section` applied
  to the restriction of `bM` to `V ⊓ U`, there are `W ⊆ V ⊓ U` containing `x` and a
  section `s` of `p.over W`. Then `free (Fin n) ≅ N.over W ≅ kernel (p.over W) ⊞ M.over
  W ≅ (kernel p ⊞ M).over W` by `restrictFreeIso`, `isoKernelBiprodOfSection` and
  `overKernelBiprodIso`.
- `exists_finite_presentation_over_cokernel φ b' b`: if `b' : free (Fin a) ≅ E'.over W`
  and `b : free (Fin c) ≅ E.over W`, then `(cokernel φ).over W` has a presentation with
  finitely many generators and relations. Proof: restriction to `W` preserves the
  cokernel of `φ` (`isColimitOfHasCokernelOfPreservesColimit`), and transporting along
  `b'` and `b` (`CokernelCofork.isColimitOfIsColimitOfIff`) shows that `(cokernel
  φ).over W` is a cokernel of `f := b'.hom ≫ φ.over W ≫ b.inv : free (Fin a) ⟶ free (Fin
  c)`; `presentationOfIsCokernelFree` turns this into a presentation with generators
  `Fin c` and relations `Fin a`.
- `IsFiniteLocallyFreeModule.isFinitePresentation_cokernel`. Proof: every point has a
  neighbourhood `U ⊓ V` on which both `E'` and `E` are trivialized, hence (previous
  lemma, with `restrictFreeIso`) a finite presentation of `(cokernel φ).over (U ⊓ V)`.
  These neighbourhoods, indexed by the points of `X`, cover `X` and form a
  `QuasicoherentData` all of whose presentations are finite, which is
  `SheafOfModules.IsFinitePresentation`.
