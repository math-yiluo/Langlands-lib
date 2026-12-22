# Good extensions by split base change

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, X.7.6, p. 1236, use a base extension with a copy of the
distinguished completion and two other places at each of which the
splitting field remains a field. The remark in X.9, p. 1250, explains
how to obtain these places once the initial splitting field has full
local degree at the distinguished place.

`Langlands.Stabilization.Local.GoodExtension.Statement` gives the
number-field construction. Let \(E/F\) be a finite Galois extension of
number fields. Choose a nonempty finite collection of places of \(F\),
specified by sets \(S\) of finite places and \(T\) of infinite places,
each with only one prolongation to \(E\). For any \(n\) there is a
finite Galois extension \(K/F\) and a Galois extension \(L/K\) containing
compatible copies of \(K\) and \(E\) over \(F\), such that

* \(L=KE\) and \([L:K]=[E:F]\).
* For each chosen \(v\), there are at least \(n\) distinct places of
  \(K\) over \(v\). Every \(w\) over \(v\) has \(K_w\simeq F_v\) over
  \(F_v\) and has a single prolongation to \(L\).

For one chosen place and \(n=3\), keep one of the three places and use
the other two for localization. When \(E\) splits the original torus,
its inclusion in \(L\) allows the same splitting after base change.
The existence of the original torus and the choice of \(E\) with full
local degree precede this arithmetic step in X.9. The simultaneous
version uses the same local degree comparison at each place, with
`SplitAuxiliary.Statement` providing the extension \(K\).
