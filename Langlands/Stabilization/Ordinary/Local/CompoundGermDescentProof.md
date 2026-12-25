# Proof of simultaneous comparison of split germs

`Langlands.Stabilization.Ordinary.Local.compoundGermDescent` proves
`Langlands.Stabilization.Ordinary.Local.CompoundGermDescentStatement`
(module `Langlands.Stabilization.Ordinary.Local.CompoundGermDescent`).
Besides the definitions of `Langlands.Endoscopy.Weighted.OrbitalGerm`, it
uses only the germ existence theorem
`Langlands.Endoscopy.Weighted.OrbitalGerm.exists_germ` of
`Langlands.Endoscopy.Weighted.OrbitalGermProof`. No finite dimensionality
of the local quotients enters.

Write \(P\) for `compoundEvaluation d f`, so that
\(P(\delta)=\sum_k d_k\prod_v\delta_v(f_{k,v})\).

## From the local duals to a full product neighborhood

Suppose \(P(\delta)=0\) for every tuple with \(\delta_v\) in
`geometricAt (A v) (L v)` for each \(v\). At each place choose, by
`exists_germ`, a germ map \(g_v\), that is, a linear map with range in
`geometricAt (A v) (L v)` such that \(g_v(\mathrm{eval}_i)(f)=\mathrm{eval}_i(f)\)
for \(i\) near the class, for each test \(f\). Since only the finitely many
tests \(f_{k,v}\) occur at \(v\), this agreement holds for all of them
simultaneously on one set of the filter \(L_v\) (`Filter.eventually_all`).
By `Filter.eventually_pi` these sets give a set of the product filter
`Filter.pi L`. For an index tuple \(i\) in it, the tuple of evaluations and
the tuple of their images \(g_v(\mathrm{eval}_{i_v})\) give the same value
of \(P\), term by term. The images lie in the local duals, so the value is
zero. This proves the second conjunct of the statement, and with it the
implication from the singular condition to the restricted regular one,
since vanishing on a set implies vanishing on its part over the \(R_v\).

## From the detecting sets to the local duals

Conversely, suppose that on a set of `Filter.pi L` the expression vanishes
on all evaluation tuples whose indices lie in the \(R_v\). By
`Filter.mem_pi` there are sets \(U_v\in L_v\) such that this set contains
every tuple with \(i_v\in U_v\) for all \(v\). The proof shows, by induction on a finite set \(s\) of
places (`Finset.induction_on`), that \(P(x)=0\) for every tuple \(x\) with
\(x_w\) in the local dual for \(w\in s\) and \(x_w=\mathrm{eval}_i\) for
some \(i\in U_w\cap R_w\) for \(w\notin s\).

For \(s=\varnothing\) this is the hypothesis. Add a place \(v\notin s\).
Fixing the other coordinates \(x_w\), the expression becomes evaluation
on one test at \(v\):
\[
 P(x\text{ with }x_v\text{ replaced by }\tau)=\tau(y),\qquad
 y=\sum_k\Bigl(d_k\prod_{w\ne v}x_w(f_{k,w})\Bigr)f_{k,v}.
\]
For \(i\in U_v\cap R_v\) the induction hypothesis, applied with \(x_v\)
replaced by \(\mathrm{eval}_i\), gives \(\mathrm{eval}_i(y)=0\). So
\(y\) vanishes near the class on the indices in \(R_v\), and detection
(`Detects`) puts \(y\) in `vanishing (A v) (L v)`. Every distribution in
`geometricAt (A v) (L v)`, the dual annihilator of this submodule, kills
\(y\); in particular \(x_v(y)=0\), which is the value of \(P\) at \(x\).
Taking \(s\) to be all places gives the singular condition.
