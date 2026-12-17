# Injectivity of local cohomology under the cocenter projection: proof

`Langlands.Endoscopy.LocalDuality.cocenterH1` proves
[`CocenterH1Statement`](CocenterH1.md). Let $F$ be a nonarchimedean local
field (of either characteristic), $K$ a separable closure, $H$ connected
reductive over $F$ with simply connected derived group $D$, $T$ a torus and
$q:H\to T$ an fppf quotient by $D$. Two classes in $H^1(F,H)$ that admit
locally constant representatives and have the same image in $H^1(F,T)$ are
shown to be equal.

The statement assumes `LocalCocycleComparisonStatement`. The proof introduces
this hypothesis but does not use it: it works with scheme cocycles on finite
Galois covers and applies
[`localSimplyConnectedCocycleVanishing`](../../GroupScheme/SimplyConnected/LocalCocycleVanishingProof.md)
to them directly. The hypothesis itself is proved in the Library as
`Langlands.Endoscopy.LocalDuality.localCocycleComparison`
([FiniteRecoveryProof](FiniteRecoveryProof.md)).

The argument is the twisting argument of Kottwitz, *Stable trace formula:
elliptic singular terms* (1986), proof of Theorem 1.2, p. 370, as also used in
Milne, *Algebraic Groups* (2017), Theorem 25.71, printed p. 565: twist $H$ by a
representative of one class, observe that the difference of the two classes has
trivial image in the commutative quotient, and use vanishing for the simply
connected kernel of the twisted quotient map.

## Preliminary facts about $q$

The affine structure morphism of $H$ makes its total space affine, and the
total space of $T$ is affine by `SplittingAssembly.isAffine_of_isTorus`. The
image of $D$ is represented by $D$ itself, so
`smooth_of_smooth_kernel` shows that $q$ is smooth, because its kernel $D$ is
smooth. The quotient is surjective by definition, and its kernel
`GroupScheme.kernel q` is isomorphic to $D$ (`kernelIso`), hence simply
connected by `GroupScheme.IsSimplyConnected.of_iso`.

## The relation in the torus

Choose locally constant representatives $c$ and $c'$ of the two classes, as
left cocycles of $\operatorname{Gal}(K/F)$ with values in $H(K)$. Equality of
the images, unfolded by `Quotient.exact`, gives $t\in T(K)$ with
$$
q(c'(\sigma)) = t^{-1}\,q(c(\sigma))\,\sigma(t)\qquad(\sigma\in\operatorname{Gal}(K/F)).
$$

## A common finite Galois level

The private lemma `cocycle_one` records $c(1)=1$, from the cocycle law at
$(1,1)$. By local constancy the set where both $c$ and $c'$ equal $1$ is a
neighbourhood of the identity, so
`InfiniteGalois.krullTopology_mem_nhds_one_iff_of_isGalois` gives a finite
Galois intermediate field $E$ whose fixing subgroup lies in it. As in
[FiniteRecoveryProof](FiniteRecoveryProof.md),
`GaloisCocycleFiniteRecovery.value_mul` and `GaloisCocycle.ofValues` build
scheme cocycles $\xi$ and $\zeta$ of $H$ on the cover
$\operatorname{Spec}E\to\operatorname{Spec}F$, and
`GaloisCocycleFiniteRecovery.extend_value` shows that extending their values at
$\sigma|_E$ to $K$ gives $c(\sigma)$ and $c'(\sigma)$.

For $\sigma$ fixing $E$ both cocycle values are $1$, so the relation above
gives $\sigma(t)=t$. Hence $t$ lies in `GaloisPoint.relativeFixedSubgroup` and
descends by `GaloisPoint.relativeAlgebraicDescend` to $t_0\in T(E)$ extending
to $t$. Extension commutes with $q$ and is injective
(`GaloisPoint.relativeExtend_injective`), and
`GaloisPoint.relativeExtend_conjugate_lift` compares the Galois actions; so the
values of $q_*\zeta$ and of the twist of $q_*\xi$ by $t_0$ agree at every
$\tau\in\operatorname{Gal}(E/F)$. By `GaloisCocycle.toFun_eq_of_value_eq` the
two scheme cocycles agree on all test points:
$$
q_*\zeta = (q_*\xi)^{t_0}.
$$

## Twisting by $\zeta$

The cover $\operatorname{Spec}E\to\operatorname{Spec}F$ is fpqc
(`fieldExtension_fpqc`). `finiteGaloisTwistExistence`, applied to the
conjugation action of $H$ on itself and the cocycle $\zeta$, gives a group
$H'$ over $F$ with local identifications $e$ of $H$ and $H'$ over $E$ whose
discrepancy is conjugation by $\zeta$. Because $T$ is commutative, the map $q$
descends to $r=$ `e.descendInnerQuotient q ζ he` $:H'\to T$, which is smooth
and surjective (`smooth_surjective_descendInnerQuotient`) with simply connected
kernel (`isSimplyConnected_kernel_descendInnerQuotient`).

The difference cocycle `Cocycle.innerDifference ξ ζ e he` of $H'$ maps under
$r$ to the pointwise quotient $q_*\xi\cdot(q_*\zeta)^{-1}$
(`Cocycle.map_innerDifference_toFun`). By the displayed identity and
commutativity of $T$, this is the coboundary of $t_0$, so the image of the
difference cocycle under $r$ is trivial.

## Lifting through a smooth surjection with simply connected kernel

The lemma `CocenterH1.isTrivial_of_map_isTrivial` proves: over a
nonarchimedean local field, a cocycle on a finite Galois cover is trivial if
its image under a smooth surjective homomorphism with simply connected kernel
is trivial. A trivializing cochain $v$ of the image is a point of the quotient
over a finite Galois extension $L$. The private lemma `exists_cochain_lift`
forms the pullback of the quotient map along $v$, which is smooth and
surjective over $L$; `exists_finiteSeparable_point_of_smooth` gives a point of
it over a finite separable extension of $L$, and `exists_finite_galois_algHom`
enlarges this to a finite Galois extension $E'$ of $F$. This yields a cochain
$g$ over $E'$ lifting $v$. Refining the cocycle to $E'$,
`Cocycle.kernelTwist` twists it by $g$ into a cocycle of the kernel; this is
trivial by `localSimplyConnectedCocycleVanishing`, so the refined cocycle is
trivial by `Cocycle.isTrivial_of_kernelTwist`, and the original one by
`Cocycle.IsTrivial.of_refine_fpqcCover`.

Applied to $r$, the difference cocycle is trivial. By
`Cocycle.isTrivial_innerDifference_iff`, $\xi$ and $\zeta$ are cohomologous:
there is $f\in H(E)$ with
$\zeta(\tau)=f^{-1}\,\xi(\tau)\,\tau(f)$ for $\tau\in\operatorname{Gal}(E/F)$.

## Conclusion over the separable closure

Let $a\in H(K)$ be the extension of $f$. Extension is multiplicative and
intertwines the action of $\sigma|_E$ with that of $\sigma$
(`GaloisPoint.relativeExtend_conjugate`), so the recovery identities give
$$
c'(\sigma)=a^{-1}\,c(\sigma)\,\sigma(a)\qquad(\sigma\in\operatorname{Gal}(K/F)),
$$
which is the class equality, obtained by `Quotient.sound`.

The proof depends only on the axioms `propext`, `Classical.choice` and
`Quot.sound`.
