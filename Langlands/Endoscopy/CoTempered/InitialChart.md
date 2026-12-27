# Table multiplicities on rational points

`InitialChartStatement` relates the composition-series definition of the entries in `TableJacquet` and `StarTableLift` to the rational Grothendieck groups used in `InitialTransportStatement`. This auxiliary comparison prepares the use of Aubert duality in AGIKMS, arXiv:2410.13504v3, Lemma 7.2.2(2), printed pp. 122–124. It concerns the normalized functors independently of a packet comparison.

Fix a packet table $B$, indices $H,H'$, a field $E$ with a topology, and a table Levi $P$ for the pair, with general linear factor $\mathrm{GL}_n(E)$. Let $D$ be a rational chart over a nonarchimedean local field $F$ and let $e$ identify its rational points with the ambient group at $H$ by a topological group isomorphism. The field $F$ and the table groups lie in the same universe $g$. The model spaces lie in universe $\max(g+1,r)$ for arbitrary $r$. Every point of the ambient table group is required to belong to its distinguished identity subgroup.

For a simple root subset $J$, `InitialChart.Match` requires $e$ to match the standard parabolic, Levi and unipotent subgroups with the corresponding subgroups of $P$, each by membership equivalence. For an irreducible admissible smooth complex $Y$ on the general linear factor and an irreducible admissible label $\tau$ at $H'$, form the external tensor of $Y$ and the representative of $\tau$. Pull it back through the product identification of $P$ and then through the restriction of $e$ to the rational Levi. Write $A$ for the resulting `Match.datum`.

The statement asserts that $A$ is irreducible. For every ambient irreducible admissible label $\pi$ and natural number $m$, write $\pi_F$ for the label pulled back along $e$. Use $i_J$ and $r_J$ for normalized induction and Jacquet restriction on the exact rational Grothendieck groups, and $[x:c]$ for an irreducible coefficient. The two equivalences are as follows.

* The table induction `P.induced Y τ` has multiplicity $m$ at $\pi$ if and only if $|[i_J[A]:\pi_F]|=m$.
* The normalized Jacquet module of the representative of $\pi$ along $P$ has multiplicity $m$ at the tensor on the table Levi if and only if $|[r_J[\pi_F]:A]|=m$.

The coefficients here are nonnegative. Absolute values put the comparisons in the form used for signed operators. This statement does not require, or determine, the action of the Levi Aubert operator on $A$.
