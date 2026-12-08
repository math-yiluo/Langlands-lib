# Left covariance of the long intertwining integral over \(\mathbb C\)

Let \(w=\) `permutation (m + 1) ℂ Fin.revPerm` be the permutation matrix of the longest
permutation of \(\mathrm{GL}_{m+1}(\mathbb C)\), and let \(N\) be the upper unipotent group with the
entry-product Haar measure `entryHaar ν (m + 1)`. This module proves that the long intertwining
integral \(If(g)=\int_N f(w^{-1}ug)\,du\) of a left-covariant function is left covariant for the
reversed characters. This is the covariance in the standard computation of the intertwining
operator \(M(w)\) between principal series (the left-invariance part of the proof that
\(I_{w_0}\) maps \(V(\omega')\) to \(V({}^{w_0}\omega')\), Kazhdan–Patterson, *Metaplectic forms*, §I.6).

- `prod_upperEntryPair_div`: for nonzero reals \(r_0,\dots,r_m\),
  \(\prod_{i<j}r_i/r_j=\prod_k r_k^{\,m-2k}\).
- `norm_entryScale_sq`: \(|a_i^{-1}a_j|^2=|a_j|^2/|a_i|^2\).
- `principalSeriesCharacter_rev_mul`: for characters \(\chi_i\) and \(a\in(\mathbb C^\times)^{m+1}\),
  the normalized character of \(\chi\) at the reversed torus element \((a_{m-i})_i\), times the inverse
  Jacobian \(\bigl(\prod_{i<j}|a_i^{-1}a_j|^2\bigr)^{-1}\), is the normalized character
  `principalSeriesCharacter ℂ (m + 1) (fun i => χ (m - i)) a` of the reversed characters. With
  \(r_k=|a_k|^2\), the moduli \(r_{m-i}^{m/2-i}\) of the first factor and the inverse Jacobian
  \(\prod_k r_k^{m-2k}\) (`prod_upperEntryPair_div`) combine to \(\prod_k r_k^{m/2-k}\).
- `longIntegral_diag_mul`: if \(f(\operatorname{diag}(a)\,u\,x)=\)
  `principalSeriesCharacter ℂ (m + 1) χ a`\(\,f(x)\) for all \(a\), \(u\in N\), \(x\), then for all
  \(a\), \(v\in N\) and \(g\)
  \[\int_N f(w^{-1}u\operatorname{diag}(a)vg)\,du=
    \texttt{principalSeriesCharacter ℂ (m + 1) (fun i => χ (m - i)) a}\int_N f(w^{-1}ug)\,du .\]
  The proof writes \(w^{-1}u\operatorname{diag}(a)=\operatorname{diag}(a_{m-\cdot})\,w^{-1}(t^{-1}ut)\) with
  \(t=\operatorname{diag}(a)\) (`permutation_inv_mul_diagonalUnits_mul`). It uses the covariance of
  \(f\), the change of variables `integral_conjDiag` and right invariance of `entryHaar`
  (`entryHaar_isMulRightInvariant`) to remove \(v\), and then `principalSeriesCharacter_rev_mul`.
  No integrability is needed: both sides are Bochner integrals, and the changes of variables hold
  for all functions.
