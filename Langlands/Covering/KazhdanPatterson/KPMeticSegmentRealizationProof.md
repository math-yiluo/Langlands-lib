# Construction of a matching covered segment

`kpMeticSegmentRealization` proves `KPMeticSegmentRealizationStatement` with all seven local inputs as hypotheses.

Choose a representative of the supercuspidal base of the given ordinary segment $\Delta$ and a scalar character $\chi$ of that representative. Transport the scalar character of the given ordinary action to the model of the head. By uniqueness of scalar characters and the ordinary segment formula, $\chi^{\ell(\Delta)}$ is trivial on $\mu_n$. Thus the order $s$ of $\chi$ on $\mu_n$ divides $\ell(\Delta)$. Write $\ell(\Delta)=ms$. Both factors are positive.

Form the ordinary segment $\delta$ on the same base of length $s$. Choose its head. Its scalar character on $\mu_n$ is $\chi^s$, so `exists_kpMeticFactor` gives a genuine essentially square-integrable lift. Since the order equals the block length, the cuspidality clause of the segment-head correspondence makes this lift quasicuspidal. The two-cuspidal product theorem supplies a positive reducibility exponent. `make_block` uses these data to form a covered cuspidal segment $A$ starting at zero of length $m$.

Expanding $\delta$ by $m$ recovers $\Delta$, hence $A$ has the required degree. `weakClassAt_hasHead` supplies the ordinary twists along the weak line of $A$ from the cuspidal exponent formula. The cosocle clause of the correspondence gives heads of $A$ for all compatible characters and identifies their lifts. These heads are irreducible and essentially square-integrable by the covered head hypothesis. Finally `KPMeticFactor.compatible` and `KPMeticSegmentMatch.of_cosocle` identify the given genuine factor itself as such a head, using weak linear uniqueness and the metaplectic correspondence.
