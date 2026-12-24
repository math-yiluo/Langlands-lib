# Uniqueness of the regular pair attached to an endoscopic class

This module proves `RegularPairUniquenessStatement` (module `Langlands.Stabilization.Elliptic.GaloisTransfer.RegularPairUniqueness`), the uniqueness half of `RegularTransferStatement`, which formalizes the assignment of Kottwitz, *Stable trace formula: elliptic singular terms* (1986), §6.10(b). The main result is `comesFrom_unique`: if two regular pairs $p=(c,\kappa)$ and $p'=(c',\kappa')$ come from the same endoscopic class $z$ (`ComesFrom M A z p` and `ComesFrom M A z p'`), then $p=p'$. The theorem `regularPairUniqueness` restates it in the form of the statement. No hypothesis of quasi-splitness or simple connectivity is used. The triple $A$ is a `GaloisEllipticTriple`; the proof uses its dual model and no lift of a Galois element in its extension.

Throughout, $\bar F$ is `AlgebraicClosure F`, $\beta$ is base change of rational points to $\bar F$ (`baseChangeSectionHom (algebraBaseMap F K)`), $t_H$ is the section of the chosen representative `z.val.rep` with torus $T_H$, and $j$, $j_H$ are the dual torus embeddings `M.embed` and `A.model.embed`.

## Auxiliary lemmas

The [dual pullback, centralizer and base change lemmas](../RegularTransferUnique.md) apply to both kinds of triples. The two comparison lemmas `GaloisTransfer.admissibleVia_conj` and `GaloisTransfer.exists_isConjugationComparison` use the general triple.

- `dualPullback_comp`, `dualPullback_id`: the dual pullback `dualPullback` is functorial, $\widehat{\varphi\psi}=\widehat\varphi\circ\widehat\psi$ and $\widehat{\mathrm{id}}=\mathrm{id}$. Both are immediate from the definition by associativity and the identity law of composition.
- `admissibleVia_conj`: if `AdmissibleVia M A b a f x` and `AdmissibleVia M A b a' f' x'`, then for all $v\in\widehat T'$
  $$(xx'^{-1})\,j_{a'}(v)\,(xx'^{-1})^{-1}=j_a\bigl(\widehat{f^{-1}f'}(v)\bigr).$$
  Both sides are rewritten with the two admissibility identities, after writing $f'=f\circ(f^{-1}f')$ and using `dualPullback_comp`.
- `exists_isConjugationComparison`: by the comparison axiom `DualModel.compare` applied to $e=f^{-1}f'$ and the element $xx'^{-1}\in\widehat G$ of the previous lemma, there is $g\in G(\bar F)$ with `a.IsConjugationComparison K a' g e`: the inner automorphism of $g$ restricted to $T_{\bar F}$ is $e$ followed by the inclusion of $T'_{\bar F}$.
- `eq_of_conj_s`: let $x_1,x_2\in\widehat G$ and $w$ be such that $x_i\,w(v)\,x_i^{-1}=j_a(v)$ for all $v$ and $i=1,2$. Then $x_2x_1^{-1}$ lies in $\widehat G$ and centralizes the image of $j_a$, so by the self-centralizing axiom of `IsDualEmbedding` it equals $j_a(v_0)$ for some $v_0$. If moreover $x_i s x_i^{-1}=j_a(u_i)$, then $j_a(u_2)=j_a(v_0)j_a(u_1)j_a(v_0)^{-1}=j_a(u_1)$ by commutativity of the dual torus, and $u_1=u_2$ by injectivity of $j_a$.
- `conj_baseChange_element`: given rational isomorphisms $f:T_H\to T$ and $f':T_H\to T'$ with $f(t_H)=t$, $f'(t_H)=t'$, and $g$ as above for $e=f_{\bar F}^{-1}f'_{\bar F}$, one has $g\,\beta(t)\,g^{-1}=\beta(t')$. The proof applies the conjugation comparison identity to $\beta(t_H)$, using naturality of $\beta$ (`baseChangeSectionHom_naturality`) and the description of inner automorphisms on points (`comp_innerIso_hom`, `constantPoint_self`).
- `baseChangeBasePointsEquiv_baseChangeSectionHom`, `isConj_extendSection_of_conj`: under the identification `baseChangeBasePointsEquiv` of $G_{\bar F}(\bar F)$ with the $\bar F$-points of $G$, $\beta(x)$ corresponds to `extendSection F G K x`. Hence $g\,\beta(x)\,g^{-1}=\beta(y)$ gives that the geometric classes of $x$ and $y$ agree.
- `baseChangeBasePointsEquiv_symm_toUnit`, `exists_torus_point_of_commute`: the base change of the centralizer of a strongly regular section is the centralizer of its base change (`IsRepresentedBy.baseChange` and `pointCentralizer_baseChange`). So a point $g\in G(\bar F)$ commuting with $\beta(t)$ is the image $\tau$ of a point of $T_{\bar F}$ under the base-changed inclusion (`SubgroupFunctor.mem_range`).

## Proof of `comesFrom_unique`

Unpack the two witnesses: rational isomorphisms $f,f'$, conjugators $x,x'$ and torus points $u,u'$ with $xsx^{-1}=j(u)$, $x'sx'^{-1}=j(u')$, and $\kappa$, $\kappa'$ the images of $u$, $u'$ under `toScDual`.

1. `exists_isConjugationComparison` gives $g$ with the comparison property for $e=f_{\bar F}^{-1}f'_{\bar F}$, and `conj_baseChange_element` gives $g\,\beta(t)\,g^{-1}=\beta(t')$ for the two chosen representatives $t$, $t'$ of $c$ and $c'$.
2. Hence the geometric classes of $t$ and $t'$ agree (`isConj_extendSection_of_conj`). Since $c$ and $c'$ are these classes (`c.property.choose_spec`), $c=c'$, and from now on $t=t'$ and the two tori and inclusions coincide.
3. Now $g$ commutes with $\beta(t)$, so $g$ is the image of a point $\tau$ of $T_{\bar F}$ (`exists_torus_point_of_commute`). Conjugation by $\tau$ is trivial on the commutative group $T_{\bar F}$ (`FiniteOrderStableTorusReduction.innerIso_hom_eq_id_of_comm`), and `innerIso_hom_comp` moves it along the inclusion. So the inner automorphism of $g$ is the identity on $T_{\bar F}$, and the comparison identity reads $e\circ\iota=\iota$ for the base-changed inclusion $\iota$.
4. The inclusion $\iota$ is a monomorphism, being the representing morphism of the centralizer. Cancelling it gives $e=\mathrm{id}$ (`hom_ext_points`), that is, $f_{\bar F}=f'_{\bar F}$.
5. The two admissibility identities therefore hold for the same family $w(v)=j_H(\widehat{f_{\bar F}}(v))$, and `eq_of_conj_s` gives $u=u'$. Hence $\kappa=\kappa'$, and $p=p'$.
