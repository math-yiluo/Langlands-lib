# Lifting the induction tower to the negative models

`InitialLiftStatement` combines the negative models with the original induction tower in the reconstruction used for AGIKMS, arXiv:2410.13504v3, Lemma 7.2.2(2), printed pp. 122–124. This is a derived reduction to local representation comparisons.

Take a packet table with point universe $g$ and complex carrier universe $\max(g+1,r)$, standard module data $S$ and a map $f$ from segment labels to Jacquet labels. Use the hypotheses of `InitialNegativeStatement` on the $p$-adic field data, bicontinuous field automorphism, table duality and its inverse permutation $U$, attachments, original Jacquet data $J$ and operators $T.\mathrm{jac}$, entry comparisons and self-duality on the `use` labels. Write $N=[U]^{-1}T.\mathrm{jac}[U]$ entrywise in the label and length. Fix a table label $x$, dimension function, multiset of pairs and classical parabolics $C$ satisfying the same maximal Levi matching and rank agreement at the pairs of length at least two.

Let $Q$ be an induction tower on $J$. The hypotheses `InitialLift.Inputs` are the following.

* The `isolated` labels lie among the `use` labels. On the latter, $Q.A$ gives actual induction counts at exponent zero and satisfies the cut line conditions. On the isolated labels the retained operators satisfy `InitialMovement` for $U^{-1}$.
* Take two reduced occurrences $\sigma,\tau$ with $(b,1)$ present in $\sigma$ and of multiplicity at most one in $\tau$. For $m+y>0$ require an `InitialReconstruction.Word` on $Q$ between the dual labels whenever the $(m+1)$st power of $N_{b,1}$ vanishes on the dual of $\sigma$, the ascent operator for $m,y$ has nonzero coefficient at the dual of $\tau$, and a path of $m+y$ cuts of that rank connects the groups in $J$. The zero and ascent operators here use $N$.

Then there are negative models $Z$ for these data with the given $C$ and a tower on $Z.N$ with exactly the same full induction operators, degree bound and family eligibility as $Q$. The chosen representations agree at exponent zero on `use`. For this choice, `InitialMoves.Inputs` on $Z.N$ implies `InitialChosen.Routes` for $N$ on the new tower. The adjacent swaps and leading parabolic presentations required by `InitialMoves.Inputs` remain explicit.
