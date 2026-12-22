# The geometric trace and the orbital subtraction

`GeometricTraceStatement` concerns the definition of $I^{\mathcal E}$ and $S^G$ by (10.1)–(10.2) and the first step of the proof of Theorem 10.1 in James Arthur, *A stable trace formula I. General expansions*, §10, pp. 131–132. `GeometricTrace` takes the invariant trace $I$ as a linear form on the given geometric tests. It contains the following data for each proper elliptic representative $G'$ at $V$.

* Transfer is a linear map into the quotient of the auxiliary tests by their stably null subspace. The image of $f$ is represented by every test matching $f$.
* The smaller trace $\widehat S^{\widetilde G'}$ is given on this quotient, expressing the induction hypothesis of existence and stability for the auxiliary quasi-split group. The strict decrease is `AuxiliaryTransfer.smaller`, which allows equal derived dimensions in the passage from a group that is not quasi-split to a quasi-split group.

The quotient keeps the choice of representatives out of the definition. The finite sum `proper` is the sum of the pullbacks of the smaller traces with factors $\iota(G,G')$. The equations

$$
 I^{\mathcal E}=\mathrm{proper}+\epsilon(G)S^G,
 \qquad I^{\mathcal E}=I\quad\text{if }G\text{ is quasi-split}
$$

hold as equalities of linear maps and determine both maps uniquely. The term $S^G$ is defined only with a proof of quasi-splitness. There is no assertion of stability for $S^G$ here.

On any matched family the proper sum equals its evaluation on the chosen representatives, and each lower value vanishes on stably null tests. With orbital `FormSupport` and `ProperTransfers.Matches`, subtracting (7.6) yields

$$
 (I^{\mathcal E}-I^{\mathcal E}_{\rm orb})(f)
 -\epsilon(G)(S^G-S^G_{\rm orb})(f)
 =\sum_{G'}\iota(G,G')\bigl(\widehat S^{\widetilde G'}(f')-
   \widehat S^{\widetilde G'}_{\rm orb}(f')\bigr).
$$

The auxiliary orbital expression on the right is `lowerForm orbital` on the given smaller stable coefficient family. The smaller nonorbital expansion is a subsequent induction step. The identification of the input trace with an analytic invariant trace and the transfer hypotheses are external.
