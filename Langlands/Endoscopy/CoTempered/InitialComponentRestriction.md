# Opposite Jacquet multiplicities of full Levi labels

`InitialComponentRestrictionStatement` is an internal comparison for the use of Aubert duality with Jacquet modules in the initial case of AGIKMS, arXiv:2410.13504v3, Lemma 7.2.2 and §7.3, printed pp. 122–129. It keeps the opposite parabolic in the formula.

Let $L$ be a local group with nonarchimedean ambient group $G$ and nonarchimedean open identity subgroup $K$. Fix index-two data $D$ for $K$ in $G$, a rational realization $E$ of $K$ over a nonarchimedean local field, and terminal data $C$ for $D$ matched with $E$. Choose center ranks $Z$, a finite linearly ordered indexing of the chart roots, and a full extension system $I$ for these data. Write $\pi^*$ for the full dual label of $\pi$ given by $I$.

Take full parabolics $R,Q$ with common locally compact Levi $M$ and opposite chart $O$ in $E$, in that order. Write $B$ for the local group on $M$ with identity subgroup $K\cap M$, and $J_R,J_Q$ for normalized Jacquet restriction. For any ambient label $\pi$ and any Levi label $\tau$, denote by $[V:\tau]$ the Jordan–Hölder multiplicity of the model of $\tau$ in $V$. We use labels also for their chosen models in the formulas.

* If $M\le K$, take $\tau^*$ from the connected packet models of `O.insideLevi`. Then
  $$[J_R\pi:\tau]=[J_Q\pi^*:\tau^*].$$
* Suppose the distinguished outside involution lies in $M$, with locally compact nonarchimedean structure on the intersection in $M$. Match `O.pairLevi` with terminal data on the induced index-two group. Choose a finite linearly ordered indexing of its roots and a full Levi extension system using the center ranks `Z.levi C.action.a O.exterior`. Take $\tau^*$ from this system. Then
  $$[J_Q\pi:\tau]=[J_R\pi^*:\tau^*].$$

Lean expresses each equality as equivalence of the two multiplicity predicates at every natural number. The second formula concerns the specified full Levi label even if several extensions have the same restriction to the intersection.
