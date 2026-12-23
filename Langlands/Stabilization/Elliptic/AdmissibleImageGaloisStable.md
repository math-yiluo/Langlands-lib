# Galois stability of the image of an admissible isomorphism

This module proves `admissibleImageGaloisStable : AdmissibleImageGaloisStableStatement`. The statement is the first of the five steps in `Langlands.Stabilization.Elliptic.RationalTransferSteps`, which split the existence half of the assignment in Kottwitz, *Stable trace formula: elliptic singular terms*, Math. Ann. 275 (1986), §6.10(b), printed p. 384.

Notation: $F$ is a number field and $\bar F$ is `AlgebraicClosure F`. $t_H \in T_b(F)$ is a rational point of the maximal torus of a `Choice` $b$ of the endoscopic group `A.H`. $f : T_{b,\bar F} \to T_{a,\bar F}$ is an isomorphism to the torus of a `Choice` $a$ of $G$, admissible via $x$ (`AdmissibleVia M A b a f x`). $y = i_a(f(t_H))$ is its image in $G(\bar F)$. The statement says that for every $\sigma \in \operatorname{Aut}(\bar F/F)$ the point $\sigma(y)$ is conjugate to $y$ in $G(\bar F)$ (`IsGaloisStableClass`). There is no regularity hypothesis.

The proof follows the argument given with the statement. Admissibility is Galois stable, so $\sigma(f)$ is admissible. Two admissible isomorphisms into the same torus differ by a geometric conjugation $g$. Since $t_H$ is rational, $\sigma(y) = i_a(\sigma(f)(t_H)) = g\,y\,g^{-1}$.

The module imports `Langlands.Stabilization.Elliptic.RationalTransferSteps`, `Langlands.Stabilization.Elliptic.StrongRepresentativeDescent` and `Langlands.GroupScheme.Reductive.RootDatumGaloisCoroots`.

## Transport along an automorphism over the base

The first part works over arbitrary schemes. Let $b : S' \to S$ be a morphism and $a : S' \to S'$ a morphism with $a \circ b = b$ (written `a ≫ b = b`). For a group scheme $H$ over $S$, `descentBasePoint b a ha H` (module `Langlands.GroupScheme.Torus.FrobeniusConjugate`) takes a point of $H_{S'}$ over $S'$, pulls it back along $a$, and identifies the result with a point of $H_{S'}$ again by the canonical isomorphism `descentBaseChangeIso b a ha H` between $a^*(H_{S'})$ and $H_{S'}$. Write $D_H$ for this isomorphism.

- `descentBasePoint_comp`: let $\varphi : H_{S'} \to H'_{S'}$ be any homomorphism. Transporting $\varphi(y)$ gives the transport of $y$, mapped by $D_{H'} \circ a^*\varphi \circ D_H^{-1}$.
- `descentBasePoint_map`: if $\varphi = j_{S'}$ is the base change of a homomorphism $j : H' \to H$ over $S$, then $D_H \circ a^*\varphi \circ D_{H'}^{-1} = \varphi$ by `descentBaseChangeIso_naturality`. So transport commutes with $j_{S'}$.
- `descentConj b a ha f`: let $f : T_{S'} \cong U_{S'}$ be an isomorphism of base changes of commutative group schemes over $S$. This is the isomorphism $D_U \circ a^*f \circ D_T^{-1}$ (with the commutative versions `CommGroupScheme.descentBaseChangeIso`). `groupHom_descentConj_hom` states, by `rfl`, that its underlying group homomorphism is $D_U \circ a^*f \circ D_T^{-1}$ built from the descent isomorphisms of the underlying group schemes.
- `descentBasePoint_descentConj`: let $t$ be a point of $T$ over $S$, with base change $t_{S'}$. Transport of $f(t_{S'})$ is $\mathrm{descentConj}(f)(t_{S'})$. This is `descentBasePoint_comp` combined with `StrongDescent.descentBasePoint_baseChangeSectionHom`, which says that transport fixes base changes of points over $S$.
- `descentBasePoint_baseChangeImage`: for $j : U \to H$, the transport of $j_{S'}(f(t_{S'}))$ is $j_{S'}(\mathrm{descentConj}(f)(t_{S'}))$.
- `conj_image_of_comparison`: let $f, f' : T_{S'} \cong U_{S'}$, and let $g$ be a point of $H_{S'}$ such that $j_{S'}$ followed by conjugation by $g$ equals $j_{S'} \circ f^{-1} \circ f'$, as homomorphisms $U_{S'} \to H_{S'}$. Then $g\, j_{S'}(f(y))\, g^{-1} = j_{S'}(f'(y))$ for every point $y$ of $T_{S'}$. The proof evaluates both homomorphisms at $f(y)$ and uses `comp_innerIso_hom`.
- `descentBasePoint_eq_conj`: if $g$ is as above for $f' = \mathrm{descentConj}(f)$, then transport of $j_{S'}(f(t_{S'}))$ is $g\, j_{S'}(f(t_{S'}))\, g^{-1}$.

All of these lemmas are stated for arbitrary schemes and are applied to the algebraic closure only at the end. Carried out with $\bar F$ fixed, the same computations exceed the kernel's heartbeat limit.

## Galois conjugates over the algebraic closure

Now $b$ is `algebraBaseMap F (AlgebraicClosure F)` and $a$ is `galoisBaseMap F (AlgebraicClosure F) σ`, i.e. $\operatorname{Spec}\sigma$.

- `GaloisConj.iso σ f` is `descentConj` for these maps. It is the Galois conjugate $\sigma(f)$ of an isomorphism $f : T_{\bar F} \cong U_{\bar F}$.
- `GaloisConj.galoisRepresentation_comp`: the Galois action on cocharacters (`cocharacterLattice.galoisRepresentation`) takes $\nu \circ f$ to $\sigma(\nu) \circ \sigma(f)$.
- `torusAction_apply_inv`: $\sigma$ undoes $\sigma^{-1}$ in the Galois action `torusAction` on the cocharacter lattice of a `Choice`.
- `dualPullback_galoisConj`: the dual pullback along $\sigma(f)$ of a point $z$ of the dual torus equals the dual pullback along $f$ of $z \circ \sigma$, precomposed with $\sigma^{-1}$.
- `AdmissibleVia.galoisConj`: if $f$ is admissible via $x$, then $\sigma(f)$ is admissible via $g_\sigma\, x\, h_\sigma^{-1}$. Here $g_\sigma$ and $h_\sigma$ are the elements of the L-group that realize the action of $\sigma$ on the dual tori of $T_a$ and $T_b$ (the last clause of `IsDualEmbedding`, for `M.isDual a` and `A.model.isDual b`). The element $h_\sigma$ lies in the L-group of $G$ by `EndoscopicDatum.le`. Membership of the conjugator in the dual group and the conjugation identity both follow by direct computation from these clauses and `dualPullback_galoisConj`.
- `baseChangeBasePointsEquiv_descentBasePoint`: under `baseChangeBasePointsEquiv`, transport along $\operatorname{Spec}\sigma$ becomes the action `G.affinePointMap (CommAlgCat.ofHom σ)` of $\sigma$ on $G(\bar F)$.

## The proof

- `AdmissibleVia.exists_descentBasePoint_eq_conj`: `AdmissibleVia.galoisConj` makes $\sigma(f)$ admissible. Then `exists_isConjugationComparison` (module `Langlands.Stabilization.Elliptic.RegularTransferUnique`) gives a point $g$ with `a.IsConjugationComparison K a g (f.symm ≪≫ GaloisConj.iso σ f)`. This is the hypothesis of `descentBasePoint_eq_conj` with $j = i_a$, which gives transport of $y$ equal to $g\,y\,g^{-1}$.
- `AdmissibleVia.isGaloisStableClass`: apply the group isomorphism `baseChangeBasePointsEquiv` and `baseChangeBasePointsEquiv_descentBasePoint`. This gives $\sigma(w) = c\,w\,c^{-1}$ for the image $w$ of $y$ in $G(\bar F)$ and the image $c$ of $g$, so $\sigma(w)$ and $w$ are conjugate.
- `admissibleImageGaloisStable` introduces the data of the statement and applies `AdmissibleVia.isGaloisStableClass`.
