# Rational descent of admissible torus isomorphisms

This module proves `AdmissibleDescentStatement` of `Langlands.Stabilization.Elliptic.GaloisTransfer.RationalTransferSteps`; the theorem is `Langlands.Stabilization.Elliptic.GaloisTransfer.admissibleDescent`.

## The statement

- $F$ is a number field and $G$ is a group scheme over $F$. We have `M : DualModel F G L` and `A : GaloisEllipticTriple F L`, an elliptic triple in the sense of [GaloisTriple](../GaloisTriple.md), whose extension need not have a section over the Galois group.
- $b$ is a `Choice` of the endoscopic group `A.H`, with a rational point $t\in T_b(F)$ of its torus.
- $a$ is a `Choice` of $G$, with a rational point $t'\in T_a(F)$. The inclusion $i_a:T_a\to G$ represents the centralizer of $\gamma'=i_a(t')$.
- $f:T_{b,\bar F}\cong T_{a,\bar F}$ is an isomorphism over $\bar F$ that is admissible via some $x$ (`AdmissibleVia M A b a f x`) and satisfies $f(t_{\bar F})=t'_{\bar F}$.

The conclusion is an isomorphism $f_0:T_b\cong T_a$ over $F$ whose base change is $f$ and which satisfies $f_0(t)=t'$.

In the existence part of Kottwitz, *Stable trace formula: elliptic singular terms*, Math. Ann. 275 (1986), §6.10(b), an element $\gamma_0$ of the quasi-split group comes from $\gamma_H$. `AdmissibleDescentStatement` is the step showing that, when the image is strongly regular, the torus isomorphism over $\bar F$ is defined over $F$. This module proves it by Galois descent of homomorphisms.

The argument runs as follows. Fix $\sigma\in\operatorname{Aut}(\bar F/F)$ and let $\sigma(f)$ be the Galois twist of $f$ (`AdmissibleGaloisTwist.twistIso`).

1. The twist $\sigma(f)$ is admissible (`AdmissibleGaloisTwist.admissibleVia_twistIso`).
2. Two admissible isomorphisms out of $T_{b,\bar F}$ differ by an inner automorphism. So there is $g\in G(\bar F)$ with $i_{a,\bar F}\circ(f^{-1}\circ\sigma(f))=\operatorname{Int}(g)\circ i_{a,\bar F}$; this is `exists_isConjugationComparison` of `Langlands.Stabilization.Elliptic.GaloisTransfer.RegularTransferUnique`.
3. Since $t$ and $t'$ are rational, $\sigma(f)$ also maps $t_{\bar F}$ to $t'_{\bar F}$, so $f^{-1}\circ\sigma(f)$ fixes $t'_{\bar F}$.
4. Hence $g$ commutes with $\gamma'_{\bar F}$, and so $g$ lies in $T_a(\bar F)$, the centralizer of $\gamma'_{\bar F}$.
5. Since $T_a$ is commutative, $\operatorname{Int}(g)$ is trivial on $T_a$. So $\sigma(f)=f$ for every $\sigma$, and $f$ descends.

The [point and centralizer lemmas](../AdmissibleDescent.md) apply to arbitrary tori. For a `GaloisEllipticTriple`, `GaloisTransfer.AdmissibleDescent.twistIso_hom_eq` combines them with admissibility of the twist and `exists_isConjugationComparison`. In the argument below $b$ also denotes `algebraBaseMap F K` with $K=\bar F$.

## Descent

- `galois_compatible` turns $\sigma(f)=f$ into the compatibility of $f$ with the descent isomorphisms: the base change of $f$ along $\operatorname{Spec}\sigma$, followed by the descent isomorphism of $T_a$, equals the descent isomorphism of $T_b$ followed by $f$. This is the hypothesis of `Descent.GaloisHom.iso` of `Langlands.GroupScheme.Descent.GaloisHom`.
- `exists_descent`: under `[NumberField F]`, $\bar F/F$ is Galois, and both tori are affine by `isAffineHom_choice_torus`. So `Descent.GaloisHom.iso` gives an isomorphism $T_b\cong T_a$ over $F$, and by `Descent.GaloisHom.baseChange_iso_hom` its base change is $f$. Repackaged as an isomorphism of commutative group schemes, this is $f_0$. Base change of rational points is injective (`StrongDescent.baseChangeSectionHom_injective`), so `baseChangeSectionHom_naturality` and the hypothesis $f(t_{\bar F})=t'_{\bar F}$ give $f_0(t)=t'$.
- `admissibleDescent` is `exists_descent`.
