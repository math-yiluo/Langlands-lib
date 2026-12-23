# Rational descent of admissible torus isomorphisms

This module proves `AdmissibleDescentStatement` of `Langlands.Stabilization.Elliptic.RationalTransferSteps`; the theorem is `Langlands.Stabilization.Elliptic.admissibleDescent`.

## The statement

- $F$ is a number field and $G$ is a group scheme over $F$. We have `M : DualModel F G L` and `A : EllipticTriple F L`.
- $b$ is a `Choice` of the endoscopic group `A.H`, with a rational point $t\in T_b(F)$ of its torus.
- $a$ is a `Choice` of $G$, with a rational point $t'\in T_a(F)$. The inclusion $i_a:T_a\to G$ represents the centralizer of $\gamma'=i_a(t')$.
- $f:T_{b,\bar F}\cong T_{a,\bar F}$ is an isomorphism over $\bar F$ that is admissible via some $x$ (`AdmissibleVia M A b a f x`) and satisfies $f(t_{\bar F})=t'_{\bar F}$.

The conclusion is an isomorphism $f_0:T_b\cong T_a$ over $F$ whose base change is $f$ and which satisfies $f_0(t)=t'$.

In the existence part of Kottwitz, *Stable trace formula: elliptic singular terms*, Math. Ann. 275 (1986), §6.10(b), an element $\gamma_0$ of the quasi-split group comes from $\gamma_H$. `AdmissibleDescentStatement` is the step showing that, when the image is strongly regular, the torus isomorphism over $\bar F$ is defined over $F$. This module proves it by Galois descent of homomorphisms.

The argument runs as follows. Fix $\sigma\in\operatorname{Aut}(\bar F/F)$ and let $\sigma(f)$ be the Galois twist of $f$ (`AdmissibleGaloisTwist.twistIso`).

1. The twist $\sigma(f)$ is admissible (`AdmissibleGaloisTwist.admissibleVia_twistIso`).
2. Two admissible isomorphisms out of $T_{b,\bar F}$ differ by an inner automorphism. So there is $g\in G(\bar F)$ with $i_{a,\bar F}\circ(f^{-1}\circ\sigma(f))=\operatorname{Int}(g)\circ i_{a,\bar F}$; this is `exists_isConjugationComparison` of `Langlands.Stabilization.Elliptic.RegularTransferUnique`.
3. Since $t$ and $t'$ are rational, $\sigma(f)$ also maps $t_{\bar F}$ to $t'_{\bar F}$, so $f^{-1}\circ\sigma(f)$ fixes $t'_{\bar F}$.
4. Hence $g$ commutes with $\gamma'_{\bar F}$, and so $g$ lies in $T_a(\bar F)$, the centralizer of $\gamma'_{\bar F}$.
5. Since $T_a$ is commutative, $\operatorname{Int}(g)$ is trivial on $T_a$. So $\sigma(f)=f$ for every $\sigma$, and $f$ descends.

The Lean proof follows these steps. All declarations except the final theorem are in the namespace `Langlands.Stabilization.Elliptic.AdmissibleDescent`. Below, $b$ also denotes `algebraBaseMap F K` with $K=\bar F$, and $x\mapsto x_{\bar F}$ on rational points is `baseChangeSectionHom b`.

## Points under the twist

Let $a$ be a descent datum over $b$ and let $\varphi$ be a homomorphism of base changes. `descentBasePoint_comp` says that the Galois transport (`descentBasePoint`) of $y\circ\varphi$ is the transport of $y$ composed with `descentTwist` of $\varphi$. `descent_fixed_point` follows from it together with `StrongDescent.descentBasePoint_baseChangeSectionHom` (transport fixes the base change of a rational point). It says that if $\varphi$ maps $s_{\bar F}$ to $s'_{\bar F}$ for rational points $s$ and $s'$, then so does the twist of $\varphi$. `twistIso_point` is the case of `twistIso σ f`.

The base change of a commutative torus $T$ can be written in two ways: as `((CommGroupScheme.baseChange b).obj T).toGrp`, or as `(GroupScheme.baseChange b).obj T.toGrp`. The two are definitionally equal. `point_eq_of_groupHom_eq`, `comp_hom_eq_of_eq` and `comp_comp_point` state their point equations with the homomorphisms as variables. Each use then instantiates them with exactly the terms of the goal. This keeps the definitional unfolding in the kernel small: comparing the two spellings around a large composite such as the twist is very slow there. For the same reason the generic lemmas `comp_inv_eq_of_comp_hom_eq` and `comp_comp_eq_of_comp_eq` (point equations for inverses and composites) are applied only through these specialized forms. The specialized forms are `comp_groupHom_eq`, `comp_groupHom_inv_eq` and `twist_comp_fixes_point`.

## The centralizer of the image of $t'$

- `isRepresentedBy_baseChange_point`: the base change $i_{a,\bar F}$ represents the centralizer of $\gamma'_{\bar F}$. The proof uses `SubgroupFunctor.IsRepresentedBy.baseChange`, `pointCentralizer_baseChange` and `baseChangeBasePointsEquiv_symm_toUnit`.
- `exists_torus_point`: a point $g\in G(\bar F)$ that commutes with $\gamma'_{\bar F}$ is the image of a point of $T_a(\bar F)$, by `mem_pointCentralizer` and `SubgroupFunctor.mem_range`.
- `isAffineHom_choice_torus`: the torus of a `Choice` is affine over $F$, by `SplittingAssembly.isAffine_of_isTorus`.

## The twist equals $f$

- `twist_fixes_point`: if $f$ maps $t_{\bar F}$ to $t'_{\bar F}$, then $f^{-1}\circ\sigma(f)$ fixes $t'_{\bar F}$. It is obtained from `twist_comp_fixes_point`, with the inverse of $f$ taking $t'_{\bar F}$ back to $t_{\bar F}$ and `twistIso_point`, and from `groupHom_symm_trans_hom`.
- Let $e$ be an automorphism of $T_{a,\bar F}$ and $g$ a point with $i_{a,\bar F}\circ e=\operatorname{Int}(g)\circ i_{a,\bar F}$ (`Choice.IsConjugationComparison`), and suppose $e$ fixes $t'_{\bar F}$.
  - `innerIso_fixes_point`: $\operatorname{Int}(g)$ fixes $\gamma'_{\bar F}$, by `baseChangeSectionHom_naturality`.
  - `commute_of_innerIso_fixes`: then $g$ commutes with $\gamma'_{\bar F}$, by `comp_innerIso_hom` and `constantPoint_self`.
  - `inclusion_comp_innerIso`: $i_{a,\bar F}\circ\operatorname{Int}(g)=i_{a,\bar F}$. The point $g$ comes from a point $\tau$ of the torus (`exists_torus_point`); `innerIso_hom_comp` and `FiniteOrderStableTorusReduction.innerIso_hom_eq_id_of_comm` show that $\operatorname{Int}(\tau)$ is trivial on the commutative torus.
  - `eq_id_of_fixes_point`: $e$ is the identity. This follows by cancelling the monomorphism $i_{a,\bar F}$ with `StrongDescent.cancel_mono_hom`.
- `hom_eq_of_groupHom_symm_trans_eq_id` turns $f^{-1}\circ\sigma(f)=\mathrm{id}$ into $\sigma(f)=f$.
- `twistIso_hom_eq` combines the steps. It applies `admissibleVia_twistIso` and `exists_isConjugationComparison` to $f$ and $\sigma(f)$, and then `twist_fixes_point` and `eq_id_of_fixes_point`.

## Descent

- `galois_compatible` turns $\sigma(f)=f$ into the compatibility of $f$ with the descent isomorphisms: the base change of $f$ along $\operatorname{Spec}\sigma$, followed by the descent isomorphism of $T_a$, equals the descent isomorphism of $T_b$ followed by $f$. This is the hypothesis of `Descent.GaloisHom.iso` of `Langlands.GroupScheme.Descent.GaloisHom`.
- `exists_descent`: under `[NumberField F]`, $\bar F/F$ is Galois, and both tori are affine by `isAffineHom_choice_torus`. So `Descent.GaloisHom.iso` gives an isomorphism $T_b\cong T_a$ over $F$, and by `Descent.GaloisHom.baseChange_iso_hom` its base change is $f$. Repackaged as an isomorphism of commutative group schemes, this is $f_0$. Base change of rational points is injective (`StrongDescent.baseChangeSectionHom_injective`), so `baseChangeSectionHom_naturality` and the hypothesis $f(t_{\bar F})=t'_{\bar F}$ give $f_0(t)=t'$.
- `admissibleDescent` is `exists_descent`.
