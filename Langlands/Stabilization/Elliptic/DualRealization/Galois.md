# Based Galois-equivariant root-datum equivalence from a matrix conjugation

Let $G$, $G'$ be connected reductive over $F$, with Galois pinning data $d$, $d'$ over $K=\bar F$ whose tori are maximal $F$-tori, and dual models $M$, $M'$ in matrix L-groups $\mathcal G$, $\mathcal G'\subset\mathrm{GL}_n(\mathbb C)\times\Gamma$. Let $j$, $j'$ be the dual torus embeddings of $M$, $M'$ at the choices `choiceOfTorus` of these tori ([`Pinning`](Pinning.md)). Let $A\in\mathrm{GL}_n(\mathbb C)$ and $\ell:X_*(T)\simeq X_*(T')$ satisfy
$$A\,j(z'\circ\ell)\,A^{-1}=j'(z')\qquad\text{for all }z'.$$
The module shows that, after changing $A$ by an element of $\widehat G'$, $\ell$ comes from a based, Galois-equivariant equivalence of the root data of $d$ and $d'$.

## Auxiliary results

- `equiv_eq_of_coweightEquiv`: an equivalence of root data is determined by its coweight map. `coweightEquiv_comp_apply`: the coweight map of a composite is the composite of the coweight maps in the opposite order.
- `normalizing_inv`, `normalizing_mul`, `conj_normalizing_apply`: matrices normalizing a dual torus embedding through lattice automorphisms form a group, and conjugation by $A$ carries normalization of $j$ through $\varphi$ to normalization of $j'$ through $\ell\varphi\ell^{-1}$.
- `galoisAction_coweightEquiv_apply`, `galoisAction_coweightEquiv_inv`, `galoisAction_coweightEquiv_inv'`, `comp_galoisRepresentation_eq`: the coweight map of `d.galoisAction σ` is the Galois representation of $\sigma^{-1}$ on cocharacters (`cocharacterLattice.galoisRepresentation`), and the coweight maps of $\sigma$ and $\sigma^{-1}$ are mutually inverse. This rewrites the Galois clause of `IsDualEmbedding` in terms of the root-datum automorphisms `d.galoisAction σ`.

## Main results

- `exists_weyl_comp_of_normalizing`: let $f$ be an equivalence of the root data with coweight map $\ell^{-1}$. Let $\theta,\theta'$ be automorphisms of the two root data, and let $\theta_1$, $\theta'_1$ be inverse to them on coweights. Suppose matrices $g,g'$ normalize $j$, $j'$ through the coweight maps of $\theta_1$, $\theta'_1$, and $g'^{-1}(AgA^{-1})\in\widehat G'$. Then $f\theta=(w\theta')f$ for some Weyl element $w$ of $d'$. The matrix $g'^{-1}AgA^{-1}$ normalizes $j'$, so `exists_weyl_of_dual_conj` ([`WeylTransport`](WeylTransport.md)) gives $w$. The identity is checked on coweights. Keeping $\theta$, $\theta_1$, $\theta'$, $\theta'_1$ abstract here avoids unfolding the Galois actions of the pinnings.
- `exists_weyl_comp_galoisAction`: if moreover $(g,\sigma)\in\mathcal G\Rightarrow(AgA^{-1},\sigma)\in\mathcal G'$, then for every $\sigma\in\Gamma$ the equivalence $f$ intertwines `d.galoisAction σ` and `d'.galoisAction σ` up to the Weyl group of $d'$. The Galois clause of `IsDualEmbedding` for $\sigma^{-1}$ gives lifts $(g,\sigma^{-1})\in\mathcal G$ and $(g',\sigma^{-1})\in\mathcal G'$. Their quotient after conjugation by $A$ lies in $\widehat G'$.
- `exists_dual_comp_weyl`: let $u\in\widehat G'$ realize a Weyl element $w$ of $d'$ (`exists_dual_conj_of_weyl`). Then $u^{-1}A$ conjugates $j$ into $j'$ along $w^{\vee,-1}\circ\ell$, where $w^\vee$ is the coweight map of $w$.
- `exists_based_equivariant`: suppose that both Galois actions preserve the bases, that $A$ carries $\widehat G$ onto $\widehat G'$, and that $A$ is compatible with the Galois components as above. Then there are $v\in\widehat G'$, a lattice isomorphism $\ell_1$, and an equivalence $f$ of root data such that:
  - $vA$ conjugates $j$ into $j'$ along $\ell_1$;
  - the coweight map of $f$ is $\ell_1^{-1}$;
  - $f$ carries the base of $d$ onto the base of $d'$;
  - $f$ commutes with the Galois actions: `RootPairing.Equiv.comp f (d.galoisAction σ) = RootPairing.Equiv.comp (d'.galoisAction σ) f`.

  The proof takes $f_0$ from `exists_rootPairingEquiv_of_conj` and a Weyl element $w$ with $wf_0$ based (`exists_weyl_comp_based`, [`BasedCorrection`](BasedCorrection.md)). It replaces $A$ by $vA$ (`exists_dual_comp_weyl`) and applies `exists_weyl_comp_galoisAction` to $f=wf_0$. Since both Galois actions are based, the Weyl discrepancy is trivial (`comp_eq_comp_of_weyl`).

The output of `exists_based_equivariant` is exactly the input of `GroupScheme.QuasiSplitPinnedRealizationStatement` (module `Langlands.GroupScheme.Reductive.QuasiSplitPinnedRealizationStatement`).
