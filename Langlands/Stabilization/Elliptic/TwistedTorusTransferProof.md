# Proof of the twisted torus transfer

This module proves `TwistedTorusTransferStatement` (module `Langlands.Stabilization.Elliptic.TwistedTorusTransfer`) as the theorem `Langlands.Stabilization.Elliptic.twistedTorusTransfer`. The statement is Kottwitz, *Rational conjugacy classes in reductive groups*, Duke Math. J. 49 (1982), Corollary 2.2, printed p. 788, read on rational points, for quasi-split groups over a number field whose derived groups are simply connected.

The notation is that of the statement's page. $F$ is a number field and $\bar F$ is `AlgebraicClosure F`. A subscript $\bar F$ denotes base change along `algebraBaseMap F (AlgebraicClosure F)`. $a$ is a `Choice` of $G$, with rational maximal torus $i_a : T_a \to G$ and derived subgroup $d : D \to G$ (`a.derivedInclusion`). $T$ is a torus over $F$, $f : T_{\bar F} \to T_{a,\bar F}$ an isomorphism, and for each $\sigma \in \operatorname{Aut}(\bar F/F)$ a point $g_\sigma$ of $G_{\bar F}$ compares $f$ with $\sigma(f)$. For a group $H$ over $F$, $H(\bar F)$ is the group of points of $H$ with values in $\bar F$ (`H.affinePoints (CommAlgCat.of F K)`), with the Galois action `H.affinePointMap (CommAlgCat.ofHom σ)`.

Besides Library results, the proof uses the modules `Langlands.Stabilization.Elliptic.TwistedTorusTransferAlgebra` (group theory), `Langlands.Stabilization.Elliptic.TwistedTorusRegularPoint` (a regular rational point) and `Langlands.Stabilization.Elliptic.TwistedTorusDerived` (the derived group and the central torus), and Steinberg's theorem `simplyConnectedClassRational` (module `Langlands.Stabilization.Elliptic.SimplyConnectedClassRationalProof`).

## Helper declarations

The namespace `TwistedTorusTransferProof` holds:

- `torusImage a f t`: the point $i_a(f(t))$ of $G_{\bar F}$ over $\bar F$, for $t \in T(F)$.
- `bcEquiv G`: the bijection `baseChangeBasePointsEquiv` between points of $G_{\bar F}$ over $\bar F$ and $G(\bar F)$, with $G(\bar F)$ as its stated target. `bcEquiv_comp` is its naturality for homomorphisms.
- `affinePointMap_torusImage`: $\sigma(i_a(f(t))) = g_\sigma\, i_a(f(t))\, g_\sigma^{-1}$ in $G(\bar F)$ for all $t \in T(F)$. This combines `descentBasePoint_eq_conj` and `baseChangeBasePointsEquiv_descentBasePoint` (module `Langlands.Stabilization.Elliptic.AdmissibleImageGaloisStable`).
- `mem_range_of_commute`: if the all-test centralizer of a point $W$ of $G_{\bar F}$ lies in the base change of $j : A \to G$, then every element of $G(\bar F)$ commuting with $W$ lies in the image of $A(\bar F)$. Apply the hypothesis to the test object $\bar F$ itself.
- `affinePointMap_extendSection`: points of $G(\bar F)$ extended from sections over $F$ (`extendSection`) are Galois-fixed.
- `exists_extendSection_of_fixed`: conversely, a point of $H(\bar F)$ fixed by every $\sigma$ is extended from a section over $F$. Here $\bar F/F$ is Galois since $F$ has characteristic zero, and `SimplyConnectedClassRationalProof.exists_rationalPoint_of_fixed` is Galois descent of points for the infinite extension $\bar F/F$.
- `exists_conj_extendSection`: the main argument, below.

## The main argument

`exists_conj_extendSection` proves: there is $h \in G(\bar F)$ such that $h\, i_a(f(t))\, h^{-1}$ is extended from a section of $G$ over $F$ for every $t \in T(F)$. $G$ is connected reductive, and $D$ is simply connected by hypothesis.

1. **Decomposition.** By `exists_centralTorus_decomposition` there are a closed central subgroup $z : Z \to G$ and $m > 0$ such that every element of $G(\bar F)$ is $z(\zeta)\,d(e)$ with $\zeta \in Z(\bar F)$ and $e \in D(\bar F)$, and $z(\zeta) = d(e)$ implies $\zeta^m = 1$. $Z(\bar F)$ is commutative, and $z$ and $d$ are injective on points because they are closed immersions.
2. **A derived maximal torus.** By `exists_derived_maximalTorus` there is a maximal torus $c : C \to D$ such that $c$ followed by $d$ represents the intersection of the images of $d$ and $i_a$.
3. **A regular rational point.** By `exists_rationalPoint_pow_stronglyRegular` there is $t_0 \in T(F)$ such that the all-test centralizer of $w^m$ lies in $T_{a,\bar F}$, where $w = i_a(f(t_0))$.
4. **Galois stability in $D$.** Write $w = z(\zeta)\,d(e)$. For each $\sigma$, $\sigma(w) = g_\sigma w g_\sigma^{-1}$ by `affinePointMap_torusImage`. `stable_pow` gives $\sigma(\zeta)^m = \zeta^m$ and shows that $\sigma(e^m)$ is $D(\bar F)$-conjugate to $e^m$. So $e^m$ has a Galois-stable conjugacy class in $D$.
5. **$e^m$ is strongly regular in $D$.** By `mul_pow_of_central`, $w^m = z(\zeta^m)\,d(e^m)$. Let $x$ be a point of $D_{\bar F}$ over a test object that commutes with $e^m$. Since $z_{\bar F}$ is central (`IsCentral.baseChange`, `IsCentral.commute_values`), $d_{\bar F}(x)$ commutes with $w^m$, so it factors through $T_{a,\bar F}$ by step 3. By `exists_factor_baseChange_of_range_eq_inf` and step 2, $x$ factors through $C_{\bar F}$.
6. **Steinberg's theorem.** $D$ is simply connected, and quasi-split by `isQuasiSplit_derived`. `simplyConnectedClassRational`, applied to the torus $c$ and the point $e^m$, gives $\gamma_D \in D(F)$ and $h' \in D(\bar F)$ with $h' e^m h'^{-1} = \gamma_D$ (in $D(\bar F)$, via `baseChangeBasePointsEquiv_baseChangeSectionHom`, module `Langlands.Stabilization.Elliptic.RegularTransferUnique`).
7. **A Galois-fixed conjugate of $w^m$.** Put $h = d(h')$. As $z(\zeta^m)$ is central,
   $$h\,w^m\,h^{-1} = z(\zeta^m)\,d(h' e^m h'^{-1}) = z(\zeta^m)\,d(\gamma_D).$$
   Both factors are Galois-fixed: $\sigma(\zeta^m) = \zeta^m$ by step 4, and $\gamma_D$ is rational (`affinePointMap_extendSection`).
8. **Kottwitz's argument.** Fix $\sigma$ and $t \in T(F)$. Let $A \subseteq G(\bar F)$ be the image of $T_a(\bar F)$, a commutative subgroup. By `mem_range_of_commute` and step 3, the centralizer of $w^m$ in $G(\bar F)$ lies in $A$. Also $\sigma(w^m) = g_\sigma w^m g_\sigma^{-1}$, and $i_a(f(t)) \in A$ with $\sigma(i_a(f(t))) = g_\sigma\, i_a(f(t))\, g_\sigma^{-1}$. So `fixed_of_regular` shows that $h\, i_a(f(t))\, h^{-1}$ is fixed by $\sigma$.
9. **Descent.** By `exists_extendSection_of_fixed`, $h\, i_a(f(t))\, h^{-1}$ is extended from a section $\gamma_0$ of $G$ over $F$.

`twistedTorusTransfer` takes for $g$ the point of $G_{\bar F}$ over $\bar F$ corresponding to $h$. The identity $g\, i_a(f(t))\, g^{-1} = (\gamma_0)_{\bar F}$ is checked after applying `bcEquiv G`, by `baseChangeBasePointsEquiv_baseChangeSectionHom`.

The proof uses only the standard axioms.

## Relation to the sources

Kottwitz deduces Corollary 2.2 from his Lemma 2.1 (printed p. 787). In that lemma $G$ is quasi-split, $T$ is a maximal torus defined over $F$, and $(n_\sigma)$ are elements of the normalizer of $T$ representing a 1-cocycle in the Weyl group. The lemma states that $G/T$, with the twisted action $hT \mapsto \sigma(h)\,n_\sigma T$, has an $F$-rational point: there is $h$ with $\sigma(h)\,n_\sigma T = hT$, that is, $h^{-1}\sigma(h)\,n_\sigma \in T$, for every $\sigma$. Its proof reduces to a simply connected semisimple group and chooses a regular element $t$ among the rational points of the twisted torus. The conjugacy class of $t$ is defined over $F$, so Steinberg's theorem gives $h$ with $h t h^{-1}$ rational. Since the centralizer of $t$ is $T$, this yields the coset equation. In the proof of Corollary 2.2 the coset equation for the cocycle of the embedding shows that the conjugate of the embedding by $h$ is defined over $F$.

The proof here follows the same plan in one pass, with two differences. Instead of reducing to the simply connected case, it passes to the derived group $D$, which is simply connected by hypothesis. Since the decomposition $w = z(\zeta)\,d(e)$ is determined only up to the finite group $Z \cap D$, it works with $m$-th powers: the regular point is chosen so that $w^m$ is strongly regular (step 3), and Steinberg's theorem is applied to $e^m$ (step 6). The coset equation appears inside `fixed_of_regular` (module `Langlands.Stabilization.Elliptic.TwistedTorusTransferAlgebra`). There $g_\sigma$ plays the role of $n_\sigma$ and $A$ that of $T$, and the element $u = h^{-1}\sigma(h)\,g_\sigma$ lies in $A$ because it centralizes $w^m$. Step 8 applies this only to the images $k = i_a(f(t))$ of rational points $t \in T(F)$, for which $\sigma(k) = g_\sigma k g_\sigma^{-1}$ holds. Since $u$ commutes with $k$, $h k h^{-1}$ is fixed by $\sigma$. This is the form, on rational points, of Kottwitz's conclusion that the conjugate of the embedding by $h$ is defined over $F$.
