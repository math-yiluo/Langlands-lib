# Haar packing in a compact factorization

Let \(G=QK\) be a second countable locally compact Hausdorff group with
\(Q\) closed and \(K\) compact. Let \(\Gamma\) be a discrete subgroup of
\(G\) and \(H=\Gamma\cap Q\). The theorem `compactFactorizationHaarPacking`
chooses a compact identity neighborhood \(V\) and a finite constant \(C\).
Given finitely many distinct left \(H\)-cosets in \(\Gamma\) represented by
\(\gamma_i\), suppose that for every factorization \(qk\in\gamma_i V\) some
left translate of \(q\) by \(H\) belongs to a compact set \(S\subset Q\).
Then the number of cosets is at most \(C\mu_Q(S)\), with \(\mu_Q\) left
Haar measure on \(Q\).

The proof combines the discrete translate packing argument with the Haar
measure formula for a compact factorization. It chooses \(V\) so its
translates by \(\Gamma\) are disjoint. The preimage \(P\) of
\(\bigcup_i\gamma_i V\) in \(Q\times K\) has product measure proportional
to the number of cosets. For each \(\eta\in H\), intersect the translate
\((\eta,1)P\) with \(S\times K\). These slices are pairwise disjoint since
the elements \(\eta\gamma_i\) are distinct. Their inverse translates
cover \(P\) by the reduction hypothesis. Countability of \(H\) and left
invariance bound the product measure of \(P\) by
\(\mu_Q(S)\mu_K(K)\), giving the stated estimate.
