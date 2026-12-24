# Realization of matrix conjugations of L-groups by isomorphisms of quasi-split groups

The module proves that `StandardModel.MatrixMaximalTorusConjugacyStatement` and `GroupScheme.QuasiSplitPinnedRealizationStatement.{0}` imply `DualIsomorphismRealizationStatement` (module `Langlands.Stabilization.Elliptic.DualIsomorphismRealization`). The theorem is `dualIsomorphismRealization_of_statements`. Here $F$ is a field, $K=\bar F$, and dual tori and their pullbacks are as in module `Langlands.Stabilization.Elliptic.DualModel`.

## Auxiliary results

- `dualPullback_comp`, `dualPullback_id`: pullback of complex dual tori (`dualPullback`) is contravariantly functorial.
- `transportChoice b e c`: for an isomorphism $e:H\to H'$ and a choice $b$ for $H$, the choice for $H'$ with torus $b.\mathrm{torus}$ and inclusion $b.\mathrm{inclusion}\circ e$. Maximality is transported by `IsMaximalTorus.comp_iso`. The derived subgroup and simply connected cover are those of a choice $c$ for $H'$.
- `isConjugationComparison_transportChoice`: suppose $e$ carries the torus of $a$ onto the torus of $a'$ through $\tau$. A geometric conjugation comparison of $b$ with $a$ by $g\in H(K)$ and $\varphi$ then becomes a comparison of `transportChoice b e c` with $a'$, by $e(g)$ and $\varphi$ followed by $\tau_K$. The proof uses naturality of inner automorphisms (`innerIso_hom_comp`).

## Main results

- `torusRealization_of_comparison`: let $e:H\to H'$ carry the maximal torus of $a$ onto that of $a'$ through $\tau$. Let $A_1\in\widehat H'x$ satisfy
$$A_1\,M(a)\bigl(\widehat{\tau}(z')\bigr)\,A_1^{-1}=M'(a')(z')\qquad\text{for all }z',$$
where $\widehat\tau$ is the dual pullback along $\tau_K$. Then `TorusRealization M M' e x` holds. For a choice $b$, take the transported choice $d=$ `transportChoice b e a'` and $f=\mathrm{id}$. Maximal tori of $H_K$ are conjugate (`maximalTorusConjugacy`, after base change by `maximalTorusBaseChange`). This gives a comparison of $b$ with $a$ and so, by `DualModel.compare`, $u\in\widehat H$ relating $M(a)$ and $M(b)$. The transported comparison gives $u'\in\widehat H'$ relating $M'(a')$ and $M'(d)$. The element
$$y=u'\,(A_1x^{-1})\,(x\,u^{-1}x^{-1})\in\widehat H'$$
satisfies the condition of `TorusRealization`. This follows from functoriality of `dualPullback` and a group identity. Here $xu^{-1}x^{-1}\in\widehat H'$ by `dual_conj_iff` ([`Transport`](Transport.md)).
- `exists_torusRealization`: assume both statements. For quasi-split $H$, $H'$ over a number field, dual models $M$, $M'$ of the same degree, and $(x,1)\mathcal G(x,1)^{-1}=\mathcal G'$, there is $e:H\cong H'$ with `TorusRealization M M' e x`. The proof has four steps.
  1. Choose based Galois pinnings $d$, $d'$ (`exists_basedPinning`, [`Pinning`](Pinning.md)).
  2. Apply `exists_latticeEquiv_of_conj_groups` ([`MatrixTorus`](MatrixTorus.md)) to the dual torus embeddings at $d$, $d'$. Its hypotheses come from `IsDualEmbedding`, and the lattices are free of finite rank because the tori split over $K$. This gives $y\in\widehat H'$ and $\ell$ with $yx$ conjugating the embeddings along $\ell$.
  3. Apply `exists_based_equivariant` ([`Galois`](Galois.md)) to $A=yx$. This gives $v\in\widehat H'$, $\ell_1$, and a based Galois-equivariant equivalence $f$ with coweight map $\ell_1^{-1}$.
  4. `QuasiSplitPinnedRealizationStatement` realizes $f$ by $e:H\cong H'$ and $\tau$, whose cocharacter map is $\ell_1$. Then `torusRealization_of_comparison` applies with $A_1=vyx$.
- `dualIsomorphismRealization_of_statements`: the statement form of `exists_torusRealization`.

This is the argument of Kottwitz, *Stable trace formula: cuspidal tempered terms* (1984), §§7.5–7.6, as described for `DualIsomorphismRealizationStatement`, with the conjugacy of maximal tori (Borel, *Linear algebraic groups* (1991), Corollary 11.3(1)) and the realization of based root-datum isomorphisms by pinned isomorphisms (Conrad, *Reductive group schemes* (2014), Theorem 7.1.9(3) and Proposition 7.2.11) as the two inputs.
