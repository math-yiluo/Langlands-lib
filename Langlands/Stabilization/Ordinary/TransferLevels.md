# Transfer on the projected Hecke space

`ProjectedTransfer.Levels` combines the maps in
[`TransferGluing`](TransferGluing.md) with the central projection and
outside extension of
[`ProjectedTests`](../../TraceFormula/Ordinary/ProjectedTests.md).
It is an internal comparison of these constructions.

Fix a central datum \(A\). At index \(i\) let \(L_i\) be a level for
\(A\), with places \(V_i\) containing the exceptional set of the transfer
datum \(D\). Write \(p\) for `A.project`, \(a_i\) for `L_i.adelic` and
\(\ell_i\) for `L_i.lift`. Assume linear maps
\[
 r_i : \mathcal H_{V_i}\longrightarrow L_i.\mathrm{space},\qquad
 v_i : \mathcal H'_{V_i}\longrightarrow Y
\]
satisfying `Compatible` on specified strongly regular rows.

Since \(a_i\) is injective, `family` can use \(a_i r_i\) as its
realization into \(\operatorname{im}p\). For an enlargement preserving
the target evaluation, `enlarges_of_lift` shows that it suffices to
check preservation of \(\ell_i r_i\) on the source. This follows by
applying \(p\) and using `project_lift`. The hypothesis `Covers` asks
that for each norm-one test \(x\) there be a level and a test \(b\)
in the image of \(r_i\) such that \(p(x)=a_i(b)\). By unpacking both
images, `covers_iff` identifies this with coverage of the projected
space by the family.

Assume this coverage, common enlargements preserving the two maps,
and `TransferData.Hypotheses`. Then `projected` is the glued evaluation
on \(\operatorname{im}p\) and `normOne` is its pullback by \(p\). For
every `IsTransferAt` pair \((f,g)\) at \(V_i\), `normOne_match` gives
\[
 p(x)=a_i(r_i f)\quad\Longrightarrow\quad
 \operatorname{normOne}(x)=v_i(g).
\]
In `normOne_eq_iff` a linear map \(w\) on the norm-one tests equals this
pullback exactly when it vanishes on \(\ker p\) and
\(w(\ell_i(r_i f))=v_i(g)\) for all such pairs. Indeed, choose a finite
representative by coverage and a match by `TransferData.existsAt`.
The difference between the given test and the distinguished lift lies
in \(\ker p\). The converse follows from the matching formula and
factorization through \(p\).

These results need no surjectivity onto an individual level. They
assume the realizations and orbital comparisons, so they do not by
themselves establish coverage or stability of a particular distribution.
