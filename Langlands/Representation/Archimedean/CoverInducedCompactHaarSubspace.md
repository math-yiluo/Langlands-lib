# Closed invariant subspaces in the compact Haar realization

Let \(V\) be the smooth compact picture of a minimal parabolic induction on a
finite central cover, with isometric inducing action on a complex Banach space
\(W\). Write \(j\) for the map to \(L^2(\widetilde K,W)\) for normalized Haar
measure. For a closed \(\widetilde K\)-invariant complex subspace \(S\) of \(V\),
`inducedFamilyCompactToLp_mem_haarClosure_iff` proves
\[
  j(v)\in\overline{j(S)}^{\,L^2}\quad\Longleftrightarrow\quad v\in S .
\]

For each smooth weight, `CoverInducedCompactHaarAveraging` lifts the Haar
average to a continuous map from the Haar closure of \(j(V)\) to \(V\).
On \(j(S)\) its values belong to \(S\) by invariance and closedness. Thus the
same holds at \(j(v)\) whenever \(j(v)\in\overline{j(S)}^{\,L^2}\).
Smooth approximation in the lifted compact charts gives uniform density of
smooth weights. The weak integral defining the average of \(v\) depends
continuously on the weight, so all continuous weights yield averages in \(S\).
The seminorm approximate identity of `CompactGroupAverage` puts \(v\) in the
closure of \(S\), which is \(S\). The reverse implication follows directly
from the definition of the Haar closure.
