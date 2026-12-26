# Rationality of Galois-stable strongly regular classes

This module proves `StronglyRegularStableClassRationalStatement` (module `Langlands.Stabilization.Elliptic.RationalTransferSteps`) as the theorem `Langlands.Stabilization.Elliptic.stronglyRegularStableClassRational`. The statement is the strongly regular case of Kottwitz, *Rational conjugacy classes in reductive groups*, Duke Math. J. 49 (1982), Theorem 4.1, printed p. 791: in a quasi-split group whose derived group is simply connected, a Galois-stable geometric conjugacy class of a point whose centralizer is a maximal torus contains a rational point.

## Notation

$F$ is a number field and $\bar F$ is `AlgebraicClosure F`. A subscript $\bar F$ denotes base change along `algebraBaseMap F (AlgebraicClosure F)`. $a$ is a `Choice` of $G$, with rational maximal torus $T$ (`a.torus`) and inclusion $i : T \to G$ (`a.inclusion`). For $\sigma \in \operatorname{Aut}(\bar F/F)$:

- $\sigma(p)$, for a point $p$ of a base change $H_{\bar F}$ over $\bar F$, is `GaloisPointComparison.rationalConjugate F K H σ p`. The lemma `baseChangeBasePointsEquiv_rationalConjugate` identifies it, under `baseChangeBasePointsEquiv`, with the Galois action `affinePointMap` on $H(\bar F)$ used in `IsGaloisStableClass`, and `rationalConjugate_eq_descentBasePoint` identifies it with the transport `descentBasePoint` along $\operatorname{Spec}\sigma$.
- $\sigma(f)$, for an isomorphism $f$ of base changes of commutative group schemes, is `GaloisConj.iso σ f` (module `Langlands.Stabilization.Elliptic.AdmissibleImageGaloisStable`). For an automorphism of $T_{\bar F}$ it equals `torusAutGaloisTransport F K σ f` (`torusAutGaloisTransport_eq`, by `rfl`).
- $\sigma \cdot \nu$ is the Galois action `cocharacterLattice.galoisRepresentation` on cocharacters of base-changed tori.

Composites of morphisms are written in diagrammatic order, as in Lean: $f \gg w$ is $f$ followed by $w$.

## The proof

Let $y$ be a point of $G_{\bar F}$ over $\bar F$ whose centralizer is represented by $i_{\bar F}$ and whose class is Galois stable.

1. **The point lies in the torus.** $y$ commutes with itself, so $y = i_{\bar F}(\tau)$ for a point $\tau$ of $T_{\bar F}$ over $\bar F$.
2. **Conjugators.** By `exists_conj_rationalConjugate`, for each $\sigma$ there is $g_\sigma$ with $\sigma(y) = g_\sigma\, y\, g_\sigma^{-1}$. The centralizer of $\sigma(y)$ is again the range of $i_{\bar F}$ (`range_eq_pointCentralizer_rationalConjugate`): transport along $\operatorname{Spec}\sigma$ takes the centralizer of $y$ to the centralizer of $\sigma(y)$ (`descentTransport_pointCentralizer`) and fixes the range of a base-changed homomorphism (`descentTransport_range_baseChange`). Hence $g_\sigma$ normalizes $i_{\bar F}$ (`mem_normalizerPoints_of_conj`): there is an automorphism $w_\sigma$ of $T_{\bar F}$ with `IsNormalizingPoint` $i_{\bar F}\ g_\sigma\ w_\sigma$, that is, $i_{\bar F} \gg \operatorname{Int}(g_\sigma) = w_\sigma \gg i_{\bar F}$.
3. **The cocycle.** `normalizing_cocycle`: $w_{\sigma\tau} = w_\sigma \gg \sigma(w_\tau)$. Both $\sigma(g_\tau)\, g_\sigma$ and $g_{\sigma\tau}$ conjugate $y$ to $(\sigma\tau)(y)$. So $g_{\sigma\tau}^{-1}\,\sigma(g_\tau)\, g_\sigma$ commutes with $y$, lies in the range of $i_{\bar F}$, and acts trivially on the commutative torus (`isNormalizingPoint_refl_of_range`). The point $\sigma(g_\tau)\, g_\sigma$ normalizes through $w_\sigma \gg \sigma(w_\tau)$ (`IsNormalizingPoint.rationalConjugate` and `IsNormalizingPoint.mul`). Uniqueness of the normalizing automorphism (`IsNormalizingPoint.unique`, $i_{\bar F}$ being a monomorphism) gives the identity. In the same way $w_\sigma$ is the identity whenever $\sigma(y) = y$ (`normalizing_eq_refl_of_fixed`), in particular $w_1 = \mathrm{id}$.
4. **The twisted action.** `twistedRepresentation` is the action $\sigma \star \nu = (\sigma \cdot \nu) \gg w_\sigma^{-1}$ on $X_*(T_{\bar F})$. It is multiplicative by step 3, `GaloisConj.galoisRepresentation_comp` and `galoisConj_iso_symm`. Its kernel is open (`twistedRepresentation_ker_isOpen`): it contains the automorphisms that fix both a finite extension whose fixing automorphisms act trivially on $X_*(T_{\bar F})$ (`torusLatticeGaloisContinuity`) and a finite extension whose fixing automorphisms fix $y$ (`GaloisPointComparison.exists_finite_fixing_rationalPoints`). On such automorphisms $w_\sigma$ is the identity by step 3.
5. **The twisted torus.** The cocharacter lattice of the split torus $T_{\bar F}$ is free of finite rank (`IsSplitTorus.free_finite_cocharacterLattice`). `torusGaloisCocharacterRealization` gives a torus $S$ over $F$ and a Galois equivariant isomorphism $e : (X_*(T_{\bar F}), \star) \to X_*(S_{\bar F})$. Since both tori split over $\bar F$, $e^{-1}$ is induced by an isomorphism $f : S_{\bar F} \to T_{\bar F}$ (`DualRealization.exists_iso_of_cocharacterEquiv`, from `IsSplitTorus.exists_hom_of_cocharacterMap` and `IsSplitTorus.hom_ext_of_cocharacters_over_field`).
6. **Comparison.** `galoisConj_iso_eq_trans`: $\sigma(f) = f \gg w_\sigma$. Both sides are homomorphisms out of the split torus $S_{\bar F}$, so it suffices to compare them on cocharacters $\sigma \cdot \mu$. There $(\sigma \cdot \mu) \gg \sigma(f) = \sigma \cdot (\mu \gg f) = \sigma \cdot e^{-1}(\mu)$. Equivariance of $e$ gives $(\sigma \cdot \mu) \gg f = e^{-1}(\sigma \cdot \mu) = \sigma \star e^{-1}(\mu)$, so $(\sigma \cdot \mu) \gg f \gg w_\sigma = \sigma \cdot e^{-1}(\mu)$. Hence $f^{-1} \gg \sigma(f) = w_\sigma$, and $g_\sigma$ satisfies `a.IsConjugationComparison K a g_σ (f.symm ≪≫ GaloisConj.iso σ f)`.
7. **The rational point.** `descentBasePoint_twistedPoint` (stated over arbitrary schemes) shows that $p = f^{-1}(\tau)$ is fixed by every $\sigma$. Transport commutes with $i_{\bar F}$ (`descentBasePoint_map`), and $g_\sigma\, i_{\bar F}(\tau)\, g_\sigma^{-1} = i_{\bar F}(w_\sigma(\tau))$. Since $i_{\bar F}$ is a monomorphism, $\sigma(\tau) = w_\sigma(\tau)$. Transport of $p$ is $\sigma(f)^{-1}$ applied to $\sigma(\tau)$ (`descentBasePoint_comp`, `groupHom_descentConj_hom`, `descentConj_symm`). By step 6, $\sigma(f)^{-1} = w_\sigma^{-1} \gg f^{-1}$, so $\sigma(p) = \tau \gg w_\sigma \gg w_\sigma^{-1} \gg f^{-1} = p$. A Galois-fixed point comes from a rational point $s \in S(F)$ (`TwistedTorusTransferProof.exists_extendSection_of_fixed`), and $i(f(s)) = i(\tau) = y$. These steps are `exists_twistedTorus`.
8. **Conclusion.** `twistedTorusTransfer` (module `Langlands.Stabilization.Elliptic.TwistedTorusTransferProof`), applied to $S$ and $f$, gives one point $g$ of $G_{\bar F}$ conjugating $i(f(t))$ into $G(F)$ for every $t \in S(F)$. At $t = s$ this is $g\, y\, g^{-1} = \gamma_0$ with $\gamma_0 \in G(F)$, which is `stronglyRegularStableClassRational`.

## Helper declarations

The proof uses the following results. Unqualified names here belong to
`Langlands.Stabilization.Elliptic.StronglyRegularStableClassRationalProof`.

- `SubgroupFunctor.range_iso_comp`: precomposition with an isomorphism does not change the range of a homomorphism.
- `postcomp`, `postcomp_apply`: the linear map $\nu \mapsto \nu \gg \varphi$ on cocharacter lattices.
- `Endoscopy.TransferFactor.groupHom_comp_groupHom`: the underlying group homomorphism of a composite is the composite (`rfl`).
- `rationalConjugate_eq_symm`: the action of $\sigma$ on points of $H_{\bar F}$ is precomposition with $\operatorname{Spec}\sigma$ under `baseChangeBasePointsEquiv`. It rests on `rationalConjugate_eq_ringTestMap` (module `Langlands.GroupScheme.Rational.TripleParabolicDescent`).
- `DualModelConstruction.conj_mul_conj`, `commute_inv_mul_of_conj_eq`: two identities in groups.
- `twistedRepresentation_apply`: the formula for $\sigma \star \nu$ (`rfl`).

`descentTransport_pointCentralizer` generalizes `descentTransport_pointCentralizer_of_eq_or_inv` (module `Langlands.GroupScheme.Rational.GaloisToralPointDescent`) from points fixed or inverted by the automorphism to arbitrary points, with the same proof.

## Relation to the sources

Kottwitz (1982), §2, printed pp. 787–788, twists a maximal $F$-torus $T$ by a 1-cocycle $(w_\sigma)$ of the Galois group in its Weyl group, obtaining an $F$-torus ${}^*T$ with the action ${}^*\sigma(t) = n_\sigma^{-1}\,\sigma(t)\, n_\sigma$, where $n_\sigma$ represents $w_\sigma$. In his proof of Corollary 2.2 the cocycle comes from elements $n_\sigma$ with $\sigma(i) = \operatorname{Int}(n_\sigma) \circ i$. Here $n_\sigma = g_\sigma$, the Weyl cocycle is the class of $w_\sigma$, and $S$ is ${}^*T$: on cocharacters, $\sigma \star \nu = (\sigma \cdot \nu) \gg w_\sigma^{-1}$ is the action ${}^*\sigma$. The point $y$ is fixed by the twisted action, so it is a rational point of ${}^*T$. Lemma 2.1 and Corollary 2.2, in the form `TwistedTorusTransferStatement`, then conjugate it into $G(F)$.

Kottwitz proves Theorem 4.1 differently, for all semisimple classes. He first reduces to an $F$-simple derived group, then treats quasi-split special unitary groups and the other simply connected groups separately, using Steinberg's cross-section (printed pp. 791–793). For strongly regular points the twisted torus argument above suffices. The hypothesis that the derived groups are simply connected enters only through `twistedTorusTransfer`. That $F$ is a number field is used there and in the Galois descent of points `TwistedTorusTransferProof.exists_extendSection_of_fixed`.

## Axioms

`stronglyRegularStableClassRational` depends only on `propext`, `Classical.choice` and `Quot.sound`.
