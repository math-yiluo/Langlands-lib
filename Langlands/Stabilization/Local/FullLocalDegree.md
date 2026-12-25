# Full local degree after a split base change

The local calculation behind the remark in Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, X.9, p. 1250,
uses two towers \(F\subset E\subset L\) and \(F\subset K\subset L\)
of number fields (scalar towers; no Galois hypothesis is needed here).
Write \(d=[E:F]\) and suppose \(e=[L:K]\le d\). Assume that the place
\(v\) of \(F\) has only one prolongation to \(E\), and that \(w\mid v\)
in \(K\) satisfies \(K_w\simeq F_v\) over \(F_v\). Then \(e=d\) and
\(w\) has only one prolongation to \(L\).

* `Langlands.Stabilization.Local.GoodExtension.finite_full` proves this
  for a finite place \(v\).
* `Langlands.Stabilization.Local.GoodExtension.infinite_full` proves it
  for an infinite place \(v\).

## Proof

A private counting lemma does the final step: if natural numbers
\(f(q)\ge d\), indexed by a finite set, sum to \(e\) with \(0<e\le d\),
then the index set has one element and \(e=d\). It is applied to the
local degrees \(f(q)=[L_q:K_w]\) for \(q\mid w\), which sum to \(e\) by
`Langlands.Global.AdelicFunctoriality.finiteLocalDegree_sum` or
`Langlands.Global.AdelicFunctoriality.infiniteLocalDegree_sum`. It
remains to prove \(d\le [L_q:K_w]\).

For any \(q\mid w\) in \(L\), restrict \(q\) to \(t\) in \(E\).
Summing local degrees over \(v\) gives \([E_t:F_v]=d\), since all
prolongations are equal to \(t\). The two versions of the calculation
prove \(d\le [L_q:K_w]\).

* Finite places: `localDegree_dvd_localDegree` gives divisibility of
  \([L_q:F_v]\) by \([E_t:F_v]\). A private lemma uses
  `localDegree_eq` (local degree equals ramification index times
  inertia degree) and multiplicativity of ramification indices and
  inertia degrees in the tower through \(K\)
  (`Ideal.ramificationIdx_tower`, `Ideal.inertiaDeg_tower`) to give
  \([L_q:F_v]=[K_w:F_v][L_q:K_w]=[L_q:K_w]\).
* Infinite places: multiply the desired inequality by the positive
  multiplicity \(m(v)\) of the infinite place. The identity
  \(m(v)[K_w:F_v]=m(w)\) of `NumberField.InfinitePlace.mult_mul_finrank`
  gives \(m(v)=m(w)\). Two more instances of that identity turn the
  inequality into \(m(t)\le m(q)\), which holds since \(m(t)\) divides
  the positive integer \(m(q)\).

In either case the sum over \(q\mid w\) is \(e>0\), so the set of
prolongations is nonempty. Its cardinality times \(d\) is at most
\(e\le d\), forcing a single summand and \(e=d\).
