# Proof of the Galois description of everywhere locally trivial torsor classes

`Langlands.GroupScheme.numberFieldHasseKernelGalois` proves
`NumberFieldHasseKernelGaloisStatement` (see
[NumberFieldHasseKernelGalois](NumberFieldHasseKernelGalois.md)): for a smooth affine group $G$ over
a number field $F$, the Galois class identifies the everywhere locally trivial torsor classes
`NumberFieldHasseKernel F G` with `GaloisKernel G`. This is the comparison of torsors with Galois
cohomology over $F$ and over its completions, as in J. S. Milne, *Algebraic Groups* (2017),
Proposition 3.50, carried out in the Library's cocycle model.

Injectivity and the inclusion of the range in `GaloisKernel` are
`galoisClass_injective` and `galoisClass_mem_galoisKernel` of
[NumberFieldHasseKernelGaloisLevel](NumberFieldHasseKernelGaloisLevel.md).

## Local triviality at a place

`galois_of_isLocallyTrivialAt` rewrites `IsLocallyTrivialAt` for the values of a refined
finite-level cocycle $\theta$ as a Galois coboundary condition over $\bar K$, and
`isTrivial_of_isLocallyTrivialAt` concludes that $\theta$ is trivial over $K$ with
`isTrivial_of_galois` of [NumberFieldHasseKernelGaloisLocal](NumberFieldHasseKernelGaloisLocal.md).
For an algebraically closed completion every cocycle satisfies the condition
(`isLocallyTrivialAt_of_isAlgClosed`), since the Galois group of its algebraic closure is trivial.

## Surjectivity

`galoisKernel_subset_range`: let $c$ be a class of `GaloisKernel G`, represented by a locally
constant cocycle $z$ satisfying the local conditions at the finite and the real places. By
`exists_level_of_isLocallyConstant`, $z$ is trivial on the fixing subgroup of a finite Galois
subextension $E$. The published `GaloisCocycleTowerRecovery.value` descends the values of $z$ to a
cocycle of $\operatorname{Gal}(E/F)$ with values in $G(E)$, and `GaloisCocycle.ofValues` turns it
into a cocycle $\theta$ on $\operatorname{Spec} E$; the values of its refinement to the algebraic
closure are those of $z$ (`value_refine`, `value_ofValues`, `extend_value`). The cocycle $\theta$ is
everywhere locally trivial: at finite and real places by the local conditions of $z$, at complex
places because the completion is isomorphic to $\mathbb C$ and hence algebraically closed. Its
refinement is therefore an everywhere locally trivial torsor class with Galois class $c$.
