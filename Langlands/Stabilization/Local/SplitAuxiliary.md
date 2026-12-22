# Auxiliary extensions split at prescribed places

The remark in Mœglin–Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 2, X.9, p. 1250, uses a finite Galois extension
of degree at least three in which one place splits completely. This
supplies two additional places in the construction of good extensions
of X.7.6, p. 1236.

`Langlands.Stabilization.Local.SplitAuxiliary.Statement` allows a
number field \(F\), a finite set \(S\) of finite places and any
\(n\in\mathbb N\). There is a finite Galois extension \(K/F\) with
\([K:F]\ge n\) in which all places of \(S\) and all infinite places
split completely. For each such \(v\), exactly \([K:F]\) places \(w\)
lie over \(v\), and \(K_w\) is isomorphic to \(F_v\) as an \(F_v\)-algebra.

The simultaneous form follows from X.3.6, p. 1170. Prescribe trivial
extensions where splitting is required and a large local degree at one
additional finite place. The sum of the local degrees gives the count
of places over each split place.
