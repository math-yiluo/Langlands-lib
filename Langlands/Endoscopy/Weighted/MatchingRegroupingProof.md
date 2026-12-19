# Proof of the regrouping of the transferred regular sum

`Langlands.Endoscopy.Weighted.matchingRegroupingStatement_holds` proves
`Langlands.Endoscopy.Weighted.MatchingRegroupingStatement`, formula (2) of
J.-L. Waldspurger, *À propos du lemme fondamental pondéré tordu*, Math. Ann.
343 (2009), §5.4, p. 153 (W4). The statement, its data and its conventions
are described on the page of the module
`Langlands.Endoscopy.Weighted.MatchingRegrouping`.

The proof is a finite regrouping. It uses

- the second identity of the fibre count
  `Langlands.Endoscopy.Weighted.matchingFibreStatement_holds` (module
  `Langlands.Endoscopy.Weighted.MatchingFibresCount`), which proves
  `Langlands.Endoscopy.Weighted.MatchingFibreStatement`: for $q$ with a
  surviving component,
  $$
  \#\{q' : \mathrm{index}(q')\ \text{surviving},\ \phi(q)\sim_M\phi(q')\}
  \cdot[Z_M(\phi(q)):\mathrm{connectedFamily}(q)]=c ;
  $$
- the lemmas `Langlands.Endoscopy.Weighted.MatchingFibresCount.isConjugate_symm`
  and `Langlands.Endoscopy.Weighted.MatchingFibresCount.isConjugate_trans` of
  the same module, which say that conjugacy under a subgroup
  (`TwistedSpace.IsConjugate`) is symmetric and transitive.

Write $S$ for the set of $q\in\Xi$ with a surviving component
(`Finset.univ.filter (fun q => surviving (index q))`) and $g_q$ for the
summand $[Z_M(\phi(q)):\mathrm{connectedFamily}(q)]\,c^{-1}\,T_q$ on the
right.

1. For $q\in S$, the hypothesis on `locus` puts $\phi(q)$ in `locus`, so by
   `covers` of `MatchingRepresentatives` it is $M$-conjugate to some
   $\delta_{r_0}$; by `separates` and transitivity, $r_0$ is the only such
   $r$. Hence $\sum_{r}[\delta_r\sim_M\phi(q)]\,g_q=g_q$
   (`Finset.sum_eq_single`).
2. Exchanging the two finite sums (`Finset.sum_comm`), the right side equals
   $\sum_r\sum_{q\in Q_r}g_q$ with
   $Q_r=\{q\in S:\delta_r\sim_M\phi(q)\}$.
3. If $Q_r$ is empty, the vanishing hypothesis gives $\Delta_rJ_r=0$, so the
   summand of $r$ in `transferredRegularSum` is $0$, as is
   $\sum_{q\in Q_r}g_q$.
4. If $Q_r$ is nonempty, take $q\in Q_r$. By symmetry and transitivity of
   conjugacy, $Q_r$ is the set of $q'\in S$ with $\phi(q)\sim_M\phi(q')$,
   so the fibre count gives
   $|Q_r|\cdot[Z_M(\phi(q)):\mathrm{connectedFamily}(q)]=c$. By the
   hypothesis on $T$, $T_q=\Delta_rJ_r/[Z_G(\delta_r):\mathrm{connected}(r)]$;
   with the nonvanishing of the index $[Z_M(\phi(q)):\mathrm{connectedFamily}(q)]$
   it follows that $g_q$ is this summand divided by $|Q_r|$ (`field_simp`).
   Summing over the $|Q_r|\neq 0$ elements of $Q_r$ gives the summand of
   $r$ in `transferredRegularSum`.

Summing over $r$ gives the left side, `transferredRegularSum`.
